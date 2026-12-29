import MarkBridge
import Shore

open MeasureTheory
noncomputable section
namespace Peaks281.MarkBridge
variable {k a b : ℕ} [NeZero k] {θ : ℝ}

/-- Equation (5) after averaging the centred sum on the first shore. -/
theorem rest_eq (ht : 0 < θ) (hu : θ < 1) (hb : 0 < b)
    (x : Fin a → Proj.Mark k) (y : Fin b → Proj.Mark k) :
    Proj.rest θ x y = shore θ x y - a * Asym.mu k θ b - shoreProj θ x y := by
  unfold Proj.rest Proj.gap shore shoreProj Moments.total
  simp_rw [Proj.lift_eq ht hu hb, Asym.centered, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_neg_distrib]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem rests_eq (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) (hb : 0 < b)
    (w : Pair a b k) :
    total θ w - Asym.mean k a b θ - bothProj θ w =
    Proj.rest θ w.1 w.2 + Proj.rest θ w.2 w.1 := by
  rw [rest_eq ht hu hb, rest_eq ht hu ha]
  unfold total Asym.mean bothProj
  ring

/-- Equations (4) and (9), with both original shores on the same sample space. -/
theorem residual_bound (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) (hb : 0 < b) :
    (∫ w, (total θ w - Asym.mean k a b θ - bothProj θ w)^2 ∂pairLaw a b k)
      ≤ Asym.errBound k a b := by
  have h1 : Integrable (fun w ↦ Proj.rest θ w.1 w.2 ^2) (pairLaw a b k) :=
    (Proj.rest_L2 ht hu hb).integrable_sq
  have h2 : Integrable (fun w ↦ Proj.rest θ w.2 w.1 ^2) (pairLaw a b k) :=
    (Proj.rest_L2 (k:=k) (a:=b) ht hu ha).integrable_sq.swap
  calc
    _ ≤ ∫ w, 2 * (Proj.rest θ w.1 w.2 ^2 + Proj.rest θ w.2 w.1 ^2) ∂pairLaw a b k := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) ((h1.add h2).const_mul 2) ?_
      refine ae_of_all _ fun w ↦ ?_
      change (total θ w - Asym.mean k a b θ - bothProj θ w)^2 ≤
        2 * (Proj.rest θ w.1 w.2 ^2 + Proj.rest θ w.2 w.1 ^2)
      rw [rests_eq ht hu ha hb]
      nlinarith [sq_nonneg (Proj.rest θ w.1 w.2 - Proj.rest θ w.2 w.1)]
    _ ≤ _ := by
      rw [integral_const_mul,integral_add h1 h2]
      have he : (∫ w, Proj.rest θ w.2 w.1 ^ 2 ∂pairLaw a b k) =
          ∫ w, Proj.rest θ w.1 w.2 ^2 ∂pairLaw b a k :=
        integral_prod_swap (μ := Moments.row (Proj.law k) b) (ν := Moments.row (Proj.law k) a)
          (fun w ↦ Proj.rest θ w.1 w.2 ^ 2)
      rw [he]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (Proj.shore_bound ht hu hb) (Proj.shore_bound ht hu ha)) (by norm_num)
end Peaks281.MarkBridge
