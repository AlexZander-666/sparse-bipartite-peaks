import Coordinates

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Peaks281.Moments
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (b : ℕ) {u : X → ℝ}

def total (u : X → ℝ) (y : Fin b → X) := ∑ j, u (y j)

theorem total_L2 (hu : MemLp u 2 μ) : MemLp (total b u) 2 (row μ b) := by
  unfold total
  apply memLp_finsetSum
  intro i _
  exact hu.comp_measurePreserving (measurePreserving_eval _ i)

theorem total_int (hu : MemLp u 2 μ) :
    (∫ y, total b u y ∂row μ b) = b * ∫ x, u x ∂μ := by
  have hi (j : Fin b) : Integrable (fun y ↦ u (y j)) (row μ b) :=
    integrable_comp_eval (μ := fun _ : Fin b ↦ μ) (i := j) (hu.integrable (by norm_num))
  unfold total
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  have he (j : Fin b) : (∫ y, u (y j) ∂row μ b) = ∫ x, u x ∂μ :=
    integral_comp_eval (μ := fun _ : Fin b ↦ μ) (i := j) hu.aestronglyMeasurable
  simp_rw [he]
  simp

theorem total_square (hu : MemLp u 2 μ) (h0 : ∫ x, u x ∂μ = 0) :
    (∫ y, total b u y ^ 2 ∂row μ b) = b * ∫ x, u x ^ 2 ∂μ := by
  have he : ∫ y, total b u y ∂row μ b = 0 := by rw [total_int μ b hu,h0,mul_zero]
  rw [← variance_of_integral_eq_zero (total_L2 μ b hu).aestronglyMeasurable.aemeasurable he,
    ← variance_of_integral_eq_zero hu.aestronglyMeasurable.aemeasurable h0]
  have ht : total b u = ∑ i : Fin b, fun y : Fin b → X ↦ u (y i) := by
    ext
    simp [total,Finset.sum_apply]
  rw [ht, variance_sum_pi (Ω := fun _ : Fin b ↦ X) (μ := fun _ ↦ μ)
    (X := fun _ ↦ u) (fun _ ↦ hu)]
  simp

theorem residual_square {U : (Fin b → X) → ℝ} {c : ℝ}
    (hU : MemLp U 2 (row μ b)) (hu : MemLp u 2 μ)
    (hm : ∫ y, U y ∂row μ b = c) (h0 : ∫ x, u x ∂μ = 0)
    (hpin : ∀ j : Fin b, (∫ y, U y * u (y j) ∂row μ b) = ∫ x, u x ^ 2 ∂μ) :
    (∫ y, (U y - c - total b u y)^2 ∂row μ b) =
    (∫ y, U y^2 ∂row μ b) - c^2 - b * ∫ x, u x ^ 2 ∂μ := by
  have hT := total_L2 μ b hu
  have hmc : MemLp (fun y ↦ U y - c) 2 (row μ b) := hU.sub (memLp_const c)
  have h1 := hU.integrable (by norm_num)
  have h2 := hT.integrable (by norm_num)
  have hp (j : Fin b) : Integrable (fun y ↦ U y * u (y j)) (row μ b) :=
    hU.integrable_mul (hu.comp_measurePreserving (measurePreserving_eval _ j))
  have hx : (∫ y, U y * total b u y ∂row μ b) = b * ∫ x, u x ^ 2 ∂μ := by
    simp only [total, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ ↦ hp i)]
    simp_rw [hpin]
    simp
  have hs : (∫ y, (U y - c)^2 ∂row μ b) = (∫ y, U y ^ 2 ∂row μ b) - c^2 := by
    have hc : Integrable (fun y ↦ U y^2 - 2 * U y * c) (row μ b) :=
      hU.integrable_sq.sub ((h1.const_mul 2).mul_const c)
    simp_rw [sub_sq]
    rw [integral_add hc (integrable_const _),
      integral_sub hU.integrable_sq ((h1.const_mul _).mul_const _), integral_mul_const,
      integral_const_mul, hm, integral_const, probReal_univ, one_smul]
    ring
  have hh : Integrable (fun y ↦ 2 * (U y - c) * total b u y) (row μ b) :=
    (hmc.const_mul 2).integrable_mul hT
  have hi : Integrable (fun y ↦ (U y - c)^2 - 2 * (U y - c) * total b u y) (row μ b) :=
    hmc.integrable_sq.sub hh
  simp_rw [sub_sq (U _ - c) (total b u _)]
  rw [integral_add hi hT.integrable_sq, integral_sub hmc.integrable_sq hh, hs,
    total_square μ b hu h0]
  simp_rw [mul_assoc, integral_const_mul, sub_mul]
  have hiu : Integrable (fun a ↦ U a * total b u a) (row μ b) := hU.integrable_mul hT
  rw [integral_sub hiu (h2.const_mul c), hx, integral_const_mul,
    total_int μ b hu, h0]
  ring
end Peaks281.Moments
