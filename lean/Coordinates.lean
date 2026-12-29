import Moments
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Function ProbabilityTheory
noncomputable section
namespace Peaks281.Moments
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  (L : X → X → ℝ) (b : ℕ)

/-- Select one coordinate in a product integral, retaining the same sampled value. -/
theorem pin (x : X) (j : Fin b) (f : X → ℝ) :
    (∫ y, F L b x y * f (y j) ∂row μ b) =
    (∫ y, L x y * f y ∂μ) * (g μ L x)^(b-1) := by
  let P (i : Fin b) (u : X) := L x u * if i = j then f u else 1
  have hp (y : Fin b → X) : F L b x y * f (y j) = ∏ i, P i (y i) := by
    simp only [P,F,Finset.prod_mul_distrib]
    simp
  simp_rw [hp]
  unfold row
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin b ↦ X) P,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have he : (∏ i ∈ Finset.univ.erase j, ∫ u, P i u ∂μ) =
      ∏ _i ∈ Finset.univ.erase j, g μ L x := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    simp [P,(Finset.mem_erase.mp hi).1,g]
  rw [he]
  simp [P,Finset.card_erase_of_mem]

theorem H_pin (hm : Measurable (uncurry L)) (hl : ∀ x y, ‖L x y‖ ≤ 1)
    (j : Fin b) {f : X → ℝ} (hf : Measurable f) (hf1 : ∀ x, ‖f x‖ ≤ 1) :
    (∫ y, H μ L b y * f (y j) ∂row μ b) =
    ∫ u, (∫ x, L x u * (g μ L x)^(b-1) ∂μ) * f u ∂μ := by
  let T := fun (x : X) (y : Fin b → X) ↦ F L b x y * f (y j)
  have ht : Integrable (uncurry T) (μ.prod (row μ b)) := by
    refine norm_integrable ((F_meas L b hm measurable_fst measurable_snd).mul
      (hf.comp ((measurable_pi_apply j).comp measurable_snd))) ?_
    intro z
    change ‖F L b z.1 z.2 * f (z.2 j)‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (norm_F L b hl _ _) (norm_nonneg _) (hf1 _)
  have mg : Measurable (g μ L) := (hm.stronglyMeasurable.integral_prod_right).measurable
  have ng (x : X) : ‖g μ L x‖ ≤ 1 :=
    norm_integral_le_of_norm_le_const (by exact ae_of_all _ (hl x)) |>.trans (by simp)
  let U := fun (x u : X) ↦ L x u * (g μ L x)^(b-1) * f u
  have hu : Integrable (uncurry U) (μ.prod μ) := by
    refine norm_integrable ((hm.mul ((mg.comp measurable_fst).pow_const _)).mul
      (hf.comp measurable_snd)) ?_
    intro z
    change ‖L z.1 z.2 * g μ L z.1 ^ (b-1) * f z.2‖ ≤ 1
    rw [norm_mul,norm_mul,norm_pow]
    exact mul_le_one₀ (mul_le_one₀ (hl _ _) (by positivity)
      (pow_le_one₀ (norm_nonneg _) (ng _))) (norm_nonneg _) (hf1 _)
  unfold H
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap ht, ← integral_integral_swap hu]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  unfold T U
  change (∫ y, F L b x y * f (y j) ∂row μ b) = ∫ u, L x u * g μ L x ^ (b-1) * f u ∂μ
  rw [pin μ L b x j f, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
