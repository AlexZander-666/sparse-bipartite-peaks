import Projection
import Kernel
import Moments
open MeasureTheory
open scoped unitInterval
open Peaks281.Asym
noncomputable section
namespace Peaks281.Proj
variable {k : ℕ} [NeZero k] {θ : ℝ}

omit [NeZero k] in
theorem norm_L (ht : 0 < θ) (hu : θ < 1) (x y : Mark k) : ‖L θ x y‖ ≤ 1 := by
  obtain ⟨ha,hb⟩ := L_bounds ht hu x y
  rwa [Real.norm_eq_abs, abs_of_nonneg ha]

theorem F_expect (b : ℕ) (θ : ℝ) (x : Mark k) :
    (∫ y, Moments.F (L θ) b x y ∂Moments.row (law k) b) = kernel k θ b x.1 := by
  rw [Moments.avg, Moments.g, L_integral]
  rfl

theorem H_expect (b : ℕ) (ht : 0 < θ) (hu : θ < 1) :
    (∫ y, Moments.H (law k) (L θ) b y ∂Moments.row (law k) b) = mu k θ b := by
  rw [Moments.H_avg _ _ _ (measurable_L θ) (norm_L ht hu)]
  simp only [Moments.g, L_integral]
  exact (first_coordinate (k := k) (kernel k θ b)).trans
    (kernel_mu (Nat.pos_of_ne_zero (NeZero.ne k)) ht b)

theorem H_two (b : ℕ) (ht : 0 < θ) (hu : θ < 1) :
    (∫ y, Moments.H (law k) (L θ) b y ^ 2 ∂Moments.row (law k) b) =
    ∫ z, W θ z.1 z.2 ^ b ∂(law k).prod (law k) :=
  Moments.H_second _ _ _ (measurable_L θ) (norm_L ht hu)

theorem L_second (θ : ℝ) (x : Mark k) :
    (∫ y, L θ x y ^ 2 ∂law k) = 1 - (2*θ - θ^2) * x.1 / k := by
  simp only [sq]
  rw [show (∫ y, L θ x y * L θ x y ∂law k) = W θ x x from rfl, pair_integral]
  simp only [if_true, min_self]
  ring

theorem F_fluctuation (ht : 0 < θ) (hu : θ < 1) {b : ℕ} (hb : 0 < b) :
    (∫ x : Mark k, ∫ y, (Moments.F (L θ) b x y - kernel k θ b x.1)^2
       ∂Moments.row (law k) b ∂law k) ≤ k / (b+1 : ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  let f := fun t : ℝ ↦ (1 - (2 * θ - θ ^ 2) * t / k) ^ (m + 1) -
       ((1 - θ / k * t) ^ 2) ^ (m + 1)
  have he (x : Mark k) :
      (∫ y, (Moments.F (L θ) (m+1) x y - kernel k θ (m+1) x.1)^2
        ∂Moments.row (law k) (m+1)) = f x.1 := by
    have h := Moments.centered_square (law k) (L θ) (m+1) (measurable_L θ)
      (norm_L ht hu) x
    simp only [Moments.g, L_integral, L_second] at h
    exact h
  simp_rw [he]
  rw [first_coordinate f]
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  convert Kernel.edge_integral m ht hu.le hk using 2
  push_cast
  ring_nf
end Peaks281.Proj
