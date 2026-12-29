import Projection
import Kernel

noncomputable section
open MeasureTheory Set
open scoped unitInterval
open Peaks281.Asym Peaks281.Kernel
namespace Peaks281.Proj

variable {k : ℕ} [NeZero k] {θ : ℝ}

theorem W_upper_left (ht : 0 < θ) (ht1 : θ < 1) (x z : Mark k) :
    W θ x z ≤ 1 - θ/k * (x.1 : ℝ) := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hsq : θ^2 ≤ θ := by nlinarith
  have hn := div_nonneg z.1.property.1 hk.le
  have hu := div_le_div_of_nonneg_right (min_le_right (x.1 : ℝ) (z.1 : ℝ)) hk.le
  rw [pair_integral, div_mul_eq_mul_div, mul_div_assoc θ (x.1 : ℝ)]
  split
  · linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg θ),
      mul_le_mul_of_nonneg_right hsq hn]
  · linarith only [mul_nonneg ht.le hn]

theorem W_upper (ht : 0 < θ) (ht1 : θ < 1) (x z : Mark k) :
    W θ x z ≤ 1 - θ/k * max (x.1 : ℝ) z.1 := by
  rcases le_total (x.1 : ℝ) z.1 with hx | hz
  · have hs : W θ x z = W θ z x := by unfold W; simp_rw [mul_comm (L θ x _)]
    rw [hs, max_eq_right hx]
    exact W_upper_left ht ht1 z x
  · rw [max_eq_left hz]
    exact W_upper_left ht ht1 x z

theorem V0_upper (ht : 0 < θ) (ht1 : θ < 1) (x z : Mark k) :
    V0 θ x z ≤ 1 - θ/k * max (x.1 : ℝ) z.1 := by
  have h (y : Mark k) := kernel_base (NeZero.pos k) ht ht1 y.1.property.1 y.1.property.2
  rcases le_total (x.1 : ℝ) z.1 with hx | hz
  · rw [max_eq_right hx]
    exact mul_le_of_le_one_left (h z).1 (h x).2
  · rw [max_eq_left hz]
    exact mul_le_of_le_one_right (h x).1 (h z).2

theorem D_bound (θ : ℝ) (x z : Mark k) :
    |W θ x z - V0 θ x z| ≤ θ ^ 2 * min (x.1 : ℝ) z.1 / k := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (NeZero.pos k)
  have hx := x.1.property
  have hz := z.1.property
  have hn : 0 ≤ min (x.1 : ℝ) z.1 / k := div_nonneg (le_min hx.1 hz.1) hk.le
  have hu : (x.1 : ℝ) * z.1 ≤ min (x.1 : ℝ) z.1 * k := by
    rcases min_choice (x.1 : ℝ) z.1 with h|h
    · rw [h]
      exact mul_le_mul_of_nonneg_left (hz.2.trans hk') hx.1
    · rw [h, mul_comm (x.1 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hx.2.trans hk') hz.1
  have ha : (x.1 : ℝ) * z.1 / (k : ℝ)^2 ≤ min (x.1 : ℝ) z.1 / k := by
    field_simp
    simpa only [mul_comm (k : ℝ)] using hu
  have hb := div_nonneg (mul_nonneg hx.1 hz.1) (sq_nonneg (k : ℝ))
  rw [W_formula, add_sub_cancel_left, D, abs_mul, abs_of_nonneg (sq_nonneg θ), mul_div_assoc (θ^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg θ)
  apply abs_le.mpr
  split <;> constructor <;> linarith

def factor (n : ℕ) (θ K : ℝ) : ℝ :=
  ((n : ℝ) + 2) * (n + 1) / 2 * (θ ^ 4 / K ^ 2)

def tri (n : ℕ) (θ K t s : ℝ) : ℝ :=
  if t ≤ s then factor n θ K * t ^ 2 * (1 - θ / K * s) ^ n else 0

theorem tri_eval (n : ℕ) (θ K : ℝ) (s : I) :
    (∫ t in (0 : ℝ)..1, tri n θ K t s) =
      ∫ t in (0 : ℝ)..(s : ℝ), factor n θ K * t ^ 2 * (1 - θ / K * s)^n := by
  have hi : Iic (s : ℝ) ∩ Ioc 0 1 = Ioc 0 (s : ℝ) := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    grind [s.property]
  have hf : (fun t ↦ tri n θ K t s) =
      (Iic (s : ℝ)).indicator (fun t ↦ factor n θ K * t ^ 2 * (1 - θ / K * s)^n) := by
    ext t; simp only [tri, indicator, mem_Iic]
  rw [hf, intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hi, intervalIntegral.integral_of_le s.property.1]

def halfSquare (n : ℕ) (θ : ℝ) (z : Mark k × Mark k) : ℝ :=
  tri n θ k z.1.1 z.2.1

theorem tri_int (n : ℕ) (θ : ℝ) :
    Integrable (halfSquare n θ) ((law k).prod (law k)) := by
  let f := fun z : Mark k × Mark k ↦
    factor n θ k * (z.1.1 : ℝ)^2 * (1 - θ / k * (z.2.1 : ℝ)) ^ n
  have hc : Continuous f := by unfold f; fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := (law k).prod (law k))
    (HasCompactSupport.of_compactSpace _)
  have hm : MeasurableSet {z : Mark k × Mark k | (z.1.1 : ℝ) ≤ (z.2.1 : ℝ)} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  exact hi.indicator hm

theorem half_integral (n : ℕ) (θ : ℝ) :
    (∫ z, halfSquare n θ z ∂(law k).prod (law k)) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, factor n θ k * t ^ 2 * (1 - θ/k*s)^n := by
  have hi (y : Mark k) :
      (∫ x, halfSquare n θ (x,y) ∂law k) =
        ∫ t in (0 : ℝ)..(y.1 : ℝ), factor n θ k * t ^ 2 * (1 - θ/k*y.1)^n :=
    (first_coordinate (k:=k) (fun t ↦ tri n θ k t y.1)).trans (tri_eval n θ k y.1)
  rw [integral_prod_symm _ (tri_int n θ)]
  simp_rw [hi]
  exact first_coordinate (k:=k) (fun s ↦
    ∫ t in (0 : ℝ)..s, factor n θ k * t ^ 2 * (1 - θ/k*s)^n)

omit [NeZero k] in
theorem tri_nonneg (ht : 0 < θ) (ht1 : θ < 1) (n : ℕ) (x z : Mark k) :
    0 ≤ tri n θ k x.1 z.1 := by
  have ha : 0 ≤ factor n θ k := by unfold factor; positivity
  have hb := kernel_base (Nat.zero_lt_of_lt x.2.isLt) ht ht1 z.1.property.1 z.1.property.2
  unfold tri
  split
  · exact mul_nonneg (mul_nonneg ha (sq_nonneg _)) (pow_nonneg hb.1 _)
  · exact le_rfl

theorem majorized (ht : 0 < θ) (ht1 : θ < 1) (n : ℕ) (z : Mark k × Mark k) :
    0 ≤ rem (n+1) (W θ z.1 z.2) (V0 θ z.1 z.2) ∧
    rem (n+1) (W θ z.1 z.2) (V0 θ z.1 z.2) ≤
      halfSquare n θ z + halfSquare n θ z.swap := by
  have h := shared_majorant n (W_bounded ht ht1 z.1 z.2).1 (V0_bounded ht ht1 z.1 z.2).1
    (W_upper ht ht1 z.1 z.2) (V0_upper ht ht1 z.1 z.2) (D_bound θ z.1 z.2)
  refine ⟨h.1, h.2.trans ?_⟩
  rcases le_total (z.1.1 : ℝ) z.2.1 with h1 | h2
  · rw [min_eq_left h1, max_eq_right h1]
    have he : halfSquare n θ z = factor n θ k * (z.1.1 : ℝ)^2 *
        (1 - θ / k * (z.2.1 : ℝ))^n := if_pos h1
    rw [he]
    exact le_add_of_nonneg_right (tri_nonneg ht ht1 n z.2 z.1)
  · rw [min_eq_right h2, max_eq_left h2]
    have he : halfSquare n θ z.swap = factor n θ k * (z.2.1 : ℝ)^2 *
        (1 - θ / k * (z.1.1 : ℝ))^n := if_pos h2
    rw [he]
    exact le_add_of_nonneg_left (tri_nonneg ht ht1 n z.1 z.2)

theorem rem_integral (ht : 0 < θ) (ht1 : θ < 1) (n : ℕ) :
    (∫ z, rem (n+1) (W θ z.1 z.2) (V0 θ z.1 z.2) ∂(law k).prod (law k)) ≤
      2 * (k : ℝ)^2 / (((n:ℝ) + 3) * (n + 4)) := by
  have hi := tri_int (k:=k) n θ
  have hj : Integrable (fun z ↦ halfSquare n θ (Prod.swap z)) ((law k).prod (law k)) :=
    hi.swap
  have hhi : Integrable (fun z ↦ halfSquare n θ z + halfSquare n θ z.swap)
      ((law k).prod (law k)) := hi.add hj
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun z ↦ (majorized ht ht1 n z).1)
    hhi (ae_of_all _ fun z ↦ (majorized ht ht1 n z).2)) ?_
  rw [integral_add hi hj, integral_prod_swap, ← two_mul, half_integral]
  exact triangles_integral n ht hk (ht1.le.trans (Nat.one_le_cast.mpr (NeZero.pos k)))

theorem equation_eight (ht : 0 < θ) (ht1 : θ < 1) {b : ℕ} (hb : 0 < b) :
    (∫ z, W θ z.1 z.2 ^ b - V0 θ z.1 z.2 ^ b -
      (b : ℝ) * D θ z.1 z.2 * V0 θ z.1 z.2 ^ (b-1) ∂(law k).prod (law k)) ≤
        2 * (k : ℝ)^2 / (((b:ℝ) + 1) * (b + 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have he (z : Mark k × Mark k) :
      W θ z.1 z.2 ^ (m+1) - V0 θ z.1 z.2 ^ (m+1) -
        (↑(m+1 : ℕ) : ℝ) * D θ z.1 z.2 * V0 θ z.1 z.2 ^ (m+1-1) =
      rem m (W θ z.1 z.2) (V0 θ z.1 z.2) := by
    simp only [rem, Nat.cast_succ, Nat.succ_sub_one, W_formula, add_sub_cancel_left]
  simp_rw [he]
  cases m with
  | zero =>
    simp_rw [rem_zero, integral_zero]
    positivity
  | succ n =>
    rw [show (↑(n+1+1 : ℕ) : ℝ) + 1 = (n:ℝ) + 3 by push_cast; ring,
      show (↑(n+1+1 : ℕ) : ℝ) + 2 = (n:ℝ) + 4 by push_cast; ring]
    exact rem_integral ht ht1 n

theorem variance_residual_bound (ht : 0 < θ) (ht1 : θ < 1) {b : ℕ} (hb : 0 < b) :
    (∫ z, W θ z.1 z.2 ^ b ∂(law k).prod (law k)) - mu k θ b ^ 2 -
      (b : ℝ) * (∫ y, ((∫ x, weighted θ (b-1) x y ∂law k) - mu k θ b)^2 ∂law k) ≤
      2 * (k : ℝ)^2 / (((b:ℝ) + 1) * (b + 2)) :=
  (equation_seven ht ht1 hb).trans_le (equation_eight ht ht1 hb)

end Peaks281.Proj

-- Type and axiom checks
#check @Peaks281.Proj.W_upper_left
#print axioms Peaks281.Proj.W_upper_left
#check @Peaks281.Proj.W_upper
#print axioms Peaks281.Proj.W_upper
#check @Peaks281.Proj.V0_upper
#print axioms Peaks281.Proj.V0_upper
#check @Peaks281.Proj.D_bound
#print axioms Peaks281.Proj.D_bound
#check @Peaks281.Proj.factor
#print axioms Peaks281.Proj.factor
#check @Peaks281.Proj.tri
#print axioms Peaks281.Proj.tri
#check @Peaks281.Proj.tri_eval
#print axioms Peaks281.Proj.tri_eval
#check @Peaks281.Proj.halfSquare
#print axioms Peaks281.Proj.halfSquare
#check @Peaks281.Proj.tri_int
#print axioms Peaks281.Proj.tri_int
#check @Peaks281.Proj.half_integral
#print axioms Peaks281.Proj.half_integral
#check @Peaks281.Proj.tri_nonneg
#print axioms Peaks281.Proj.tri_nonneg
#check @Peaks281.Proj.majorized
#print axioms Peaks281.Proj.majorized
#check @Peaks281.Proj.rem_integral
#print axioms Peaks281.Proj.rem_integral
#check @Peaks281.Proj.equation_eight
#print axioms Peaks281.Proj.equation_eight
#check @Peaks281.Proj.variance_residual_bound
#print axioms Peaks281.Proj.variance_residual_bound
