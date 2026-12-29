import Positive
import Mathlib.MeasureTheory.Measure.LevyConvergence

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace Peaks281
variable {k : ℕ} [NeZero k] {x : ℕ → Row} {l : ℝ}

def scaled (k : ℕ) (r : Row) (w : Sample r.a r.b k) : ℝ :=
  Real.sqrt r.p * (count w - mean k r)

def delta (k : ℕ) (r : Row) (z : ℝ) : ℂ :=
  charFun ((law k r).map (scaled k r)) z -
  Complex.exp (-((z : ℂ) ^ 2 * ((r.p * varS k r : ℝ) : ℂ)) / 2)

def LocalEstimate (k : ℕ) (x : ℕ → Row) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z : ℝ, |z| ≤ L →
    ‖delta k (x i) z‖ ≤ C * Real.sqrt (x i).p

theorem delta_at (k : ℕ) [NeZero k] (r : Row) (t : ℝ) :
    delta k r ((Real.sqrt (r.p * varS k r))⁻¹ * t) =
      charFun ((law k r).map (standard k r)) t -
      charFun (gaussianReal 0 1) t := by
  have hp := r.hp
  have hv := var_pos r k
  have hd := mul_pos hp hv
  have hf : standard k r = fun w ↦ (Real.sqrt (r.p * varS k r))⁻¹ * scaled k r w := by
    funext w
    unfold standard scaled
    rw [Real.sqrt_mul hp.le]
    have : 0 < Real.sqrt r.p := Real.sqrt_pos.2 hp
    field_simp
  unfold delta
  rw [hf, charFun_map_mul_comp (measurable_of_countable _).aemeasurable,
    charFun_gaussianReal]
  congr 2
  have hs : (((Real.sqrt (r.p * varS k r)) : ℂ))^2 = ↑(r.p * varS k r) := by
    exact_mod_cast Real.sq_sqrt hd.le
  have hn : (↑(Real.sqrt (r.p * varS k r)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_zero,
    mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul, zero_sub]
  push_cast at hs
  rw [← hs]
  field_simp

theorem normal_of_estimate (h : Regime x l)
    (v : Tendsto (fun i ↦ (x i).p * varS k (x i)) atTop (𝓝 (V k l)))
    (e : LocalEstimate k x) :
    TendstoInDistribution (fun i ↦ standard k (x i)) atTop (id : ℝ → ℝ)
      (fun i ↦ law k (x i)) (gaussianReal 0 1) where
  forall_aemeasurable _ := (measurable_of_countable _).aemeasurable
  tendsto := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
    intro t
    have hv : 0 < V k l := V_pos h.1 h.2.1
    let z := fun i ↦ (Real.sqrt ((x i).p * varS k (x i)))⁻¹ * t
    let u := (Real.sqrt (V k l))⁻¹ * t
    have hz : Tendsto z atTop (𝓝 u) :=
      (v.sqrt.inv₀ (Real.sqrt_pos.mpr hv).ne').mul tendsto_const_nhds
    obtain ⟨C,hC⟩ := e (|u|+1) (by positivity)
    have hbound := hz.abs.eventually (gt_mem_nhds (show |u| < |u| + 1 by linarith))
    have hh : Tendsto (fun i ↦ C * Real.sqrt (x i).p) atTop (𝓝 0) := by
      simpa using (h.2.2.2.2.1.sqrt.const_mul C)
    have hd : Tendsto (fun i ↦ delta k (x i) (z i)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hh
      filter_upwards [hC,hbound] with i hi hi'
      exact hi _ (le_of_lt hi')
    simp only [z, delta_at] at hd
    simpa [Measure.map_id] using tendsto_sub_nhds_zero_iff.mp hd
end Peaks281
