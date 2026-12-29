import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Function
noncomputable section
namespace Peaks281.Moments
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  (L : X → X → ℝ) (b : ℕ)

def F (x : X) (y : Fin b → X) := ∏ j, L x (y j)
def H (y : Fin b → X) := ∫ x, F L b x y ∂μ
def g (x : X) := ∫ y, L x y ∂μ
def W (x x' : X) := ∫ y, L x y * L x' y ∂μ
abbrev row := Measure.pi fun _ : Fin b ↦ μ

theorem avg (x : X) : (∫ y, F L b x y ∂row μ b) = (g μ L x)^b := by
  simpa only [F, row, g, Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin b) (μ := μ) (L x))

theorem pair (x x' : X) :
    (∫ y, F L b x y * F L b x' y ∂row μ b) = W μ L x x' ^ b := by
  simp only [F, ← Finset.prod_mul_distrib, W, row]
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin b) (μ := μ) (fun y ↦ L x y * L x' y))

theorem square (x : X) :
    (∫ y, F L b x y ^ 2 ∂row μ b) = (∫ y, L x y ^ 2 ∂μ)^b := by
  simpa only [W, sq] using pair μ L b x x

omit [MeasurableSpace X] in
theorem norm_F (hl : ∀ x y, ‖L x y‖ ≤ 1) (x : X) (y : Fin b → X) :
    ‖F L b x y‖ ≤ 1 := by
  unfold F
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hl _ _)

theorem F_meas {Z : Type*} [MeasurableSpace Z] {f : Z → X} {u : Z → Fin b → X}
    (hm : Measurable (uncurry L)) (hf : Measurable f) (hu : Measurable u) :
    Measurable (fun z ↦ F L b (f z) (u z)) := by
  unfold F
  exact Finset.measurable_prod _ fun j _ ↦
    hm.comp (hf.prodMk ((measurable_pi_apply j).comp hu))

theorem norm_integrable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [IsProbabilityMeasure ν] {f : Z → ℝ} (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    Integrable f ν :=
  (MemLp.of_bound (p := 1) hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hb)).integrable le_rfl

theorem H_avg (hm : Measurable (uncurry L)) (hl : ∀ x y, ‖L x y‖ ≤ 1) :
    (∫ y, H μ L b y ∂row μ b) = ∫ x, (g μ L x)^b ∂μ := by
  have hi : Integrable (uncurry (F L b)) (μ.prod (row μ b)) :=
    norm_integrable (F_meas L b hm measurable_fst measurable_snd)
      (fun _ ↦ norm_F L b hl _ _)
  unfold H
  rw [← integral_integral_swap hi]
  simp_rw [avg]

theorem H_second (hm : Measurable (uncurry L)) (hl : ∀ x y, ‖L x y‖ ≤ 1) :
    (∫ y, H μ L b y ^ 2 ∂row μ b) =
    ∫ z, W μ L z.1 z.2 ^ b ∂(μ.prod μ) := by
  let T := fun (z : X × X) (y : Fin b → X) ↦ F L b z.1 y * F L b z.2 y
  have ht : Integrable (uncurry T) ((μ.prod μ).prod (row μ b)) := by
    refine norm_integrable ?_ ?_
    · exact (F_meas L b hm (measurable_fst.comp measurable_fst) measurable_snd).mul
        (F_meas L b hm (measurable_snd.comp measurable_fst) measurable_snd)
    · intro z
      change ‖F L b z.1.1 z.2 * F L b z.1.2 z.2‖ ≤ 1
      rw [norm_mul]
      exact mul_le_one₀ (norm_F L b hl _ _) (norm_nonneg _) (norm_F L b hl _ _)
  have ha (y : Fin b → X) : H μ L b y ^ 2 = ∫ z, T z y ∂(μ.prod μ) := by
    rw [sq]
    exact (integral_prod_mul (fun x ↦ F L b x y) (fun x ↦ F L b x y)).symm
  simp_rw [ha]
  rw [← integral_integral_swap ht]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun z ↦ pair μ L b z.1 z.2))

theorem centered_square (hm : Measurable (uncurry L)) (hl : ∀ x y, ‖L x y‖ ≤ 1) (x : X) :
    (∫ y, (F L b x y - (g μ L x)^b)^2 ∂row μ b) =
      (∫ y, L x y ^ 2 ∂μ)^b - ((g μ L x)^2)^b := by
  have hf : Integrable (F L b x) (row μ b) :=
    norm_integrable (F_meas L b hm measurable_const measurable_id) (norm_F L b hl x)
  have hs : Integrable (fun y ↦ F L b x y ^ 2) (row μ b) := by
    refine norm_integrable ((F_meas L b hm measurable_const measurable_id).pow_const 2) ?_
    exact fun y ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_F L b hl x y)
  simp_rw [sub_sq]
  have hmul : Integrable (fun y ↦ 2 * F L b x y * (g μ L x)^b) (row μ b) :=
    (hf.const_mul 2).mul_const _
  have hsub : Integrable (fun y ↦ F L b x y ^ 2 - 2 * F L b x y * (g μ L x)^b) (row μ b) :=
    hs.sub hmul
  rw [integral_add hsub (integrable_const _), integral_sub hs hmul, integral_mul_const,
    integral_const_mul, integral_const, probReal_univ, one_smul, square, avg,
    ← pow_mul, ← pow_mul, Nat.mul_comm b 2]
  ring
end Peaks281.Moments
