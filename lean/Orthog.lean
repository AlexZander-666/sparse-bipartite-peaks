import OrthBase

/-! Orthogonal decomposition on the two marked shores, then the exact original variance. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace Peaks281.MarkBridge

variable {a b k : ℕ} [NeZero k] {θ : ℝ}

theorem R_orthog (ht : 0 < θ) (hu : θ < 1) (a b : ℕ) :
    (∫ ω, R θ ω * bothProj θ ω ∂pairLaw a b k) = 0 := by
  have hr : MemLp (R θ) 2 (pairLaw a b k) := R_lp ht hu measurable_fst measurable_snd
  have h₁ (m : ℕ) : Integrable (fun ω ↦ R θ ω * GS θ m ω.1) (pairLaw a b k) :=
    hr.integrable_mul (GS_lp ht hu m measurable_fst)
  have h₂ (m : ℕ) : Integrable (fun ω ↦ R θ ω * GS θ m ω.2) (pairLaw a b k) :=
    hr.integrable_mul (GS_lp ht hu m measurable_snd)
  have he (ω : Pair a b k) : R θ ω * bothProj θ ω =
      (R θ ω * GS θ b ω.1 - ((a : ℝ) / b) * (R θ ω * GS θ b ω.2)) +
      (R θ ω * GS θ a ω.2 - ((b : ℝ) / a) * (R θ ω * GS θ a ω.1)) := by
    change R θ ω * ((GS θ b ω.1 - ((a : ℝ) / b) * GS θ b ω.2) +
      (GS θ a ω.2 - ((b : ℝ) / a) * GS θ a ω.1)) = _
    ring
  simp_rw [he]
  rw [integral_add, integral_sub (h₁ b) ((h₂ b).const_mul _),
    integral_sub (h₂ a) ((h₁ a).const_mul _)]
  · simp only [integral_const_mul, R_GS_first ht hu, R_GS_second ht hu, mul_zero,
      sub_zero, add_zero]
  · exact (h₁ b).sub ((h₂ b).const_mul _)
  · exact (h₂ a).sub ((h₁ a).const_mul _)

def residual (θ : ℝ) (ω : Pair a b k) :=
  total θ ω - Asym.mean k a b θ - bothProj θ ω

omit [NeZero k] in
theorem residual_sum (θ : ℝ) (ω : Pair a b k) :
    residual θ ω = R θ ω + R θ ω.swap := by
  simp only [residual, R, total, bothProj, Asym.mean, Prod.fst_swap, Prod.snd_swap]
  ring

theorem residual_lp (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) (hb : 0 < b) :
    MemLp (residual θ) 2 (pairLaw a b k) :=
  ((total_lp ht hu a b).sub (memLp_const _)).sub (bothProj_lp ht hu ha hb)

/-- The two residuals can correlate with each other, yet each annihilates the same projection. -/
theorem orthog (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) (hb : 0 < b) :
    (∫ ω, (total θ ω - Asym.mean k a b θ - bothProj θ ω) * bothProj θ ω
      ∂pairLaw a b k) = 0 := by
  have hp := bothProj_lp (k := k) ht hu ha hb
  have hswap : (∫ ω, R θ ω.swap * bothProj θ ω ∂pairLaw a b k) = 0 := by
    have e (ω : Pair a b k) : bothProj θ ω = bothProj θ ω.swap :=
      add_comm _ _
    refine Eq.trans ?_ ((integral_prod_swap (μ := row k b) (ν := row k a)
      (fun z ↦ R θ z * bothProj θ z)).trans (R_orthog ht hu b a))
    exact integral_congr_ae (ae_of_all _ fun ω ↦ congrArg (R θ ω.swap * ·) (e ω))
  change (∫ ω, residual θ ω * bothProj θ ω ∂pairLaw a b k) = 0
  simp only [residual_sum, add_mul]
  rw [integral_add, R_orthog ht hu, hswap, add_zero]
  · exact (R_lp ht hu measurable_fst measurable_snd).integrable_mul hp
  · exact (R_lp ht hu measurable_snd measurable_fst).integrable_mul hp

/-- The full square after integration has no cross term. -/
theorem centered_square (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) (hb : 0 < b) :
    (∫ ω, (total θ ω - Asym.mean k a b θ)^2 ∂pairLaw a b k) =
      Asym.projection k a b θ + ∫ ω, residual θ ω ^ 2 ∂pairLaw a b k := by
  have hp := bothProj_lp (k := k) ht hu ha hb
  have hr := residual_lp (k := k) ht hu ha hb
  have hcross : Integrable (fun ω ↦ residual θ ω * bothProj θ ω) (pairLaw a b k) :=
    hr.integrable_mul hp
  have hz : (∫ ω, residual θ ω * bothProj θ ω ∂pairLaw a b k) = 0 :=
    orthog ht hu ha hb
  have hsq : (∫ ω, bothProj θ ω ^ 2 ∂pairLaw a b k) = Asym.projection k a b θ := by
    rw [← proj_variance ht hu ha hb, variance_eq_integral hp.aemeasurable,
      bothProj_mean ht hu ha hb]
    simp
  have e (ω : Pair a b k) : (total θ ω - Asym.mean k a b θ)^2 =
      bothProj θ ω ^ 2 + residual θ ω ^ 2 + 2 * (residual θ ω * bothProj θ ω) := by
    unfold residual
    ring
  simp_rw [e]
  rw [integral_add, integral_add hp.integrable_sq hr.integrable_sq, integral_const_mul, hz,
    hsq, mul_zero, add_zero]
  · exact hp.integrable_sq.add hr.integrable_sq
  · exact hcross.const_mul _

theorem original_mean (r : Row) :
    Peaks281.mean k r = Asym.mean k r.a r.b r.p :=
  (mean_eq r).trans (total_mean r.hp r.hlt r.a r.b)

theorem star_pos (r : Row) : 0 < Asym.star r.p := by
  unfold Asym.star
  nlinarith [r.hp, r.hlt]

theorem star_lt (r : Row) : Asym.star r.p < 1 := by
  unfold Asym.star
  nlinarith [sq_pos_of_pos (sub_pos.mpr r.hlt)]

/-- Exact finite-sample variance, with the unaltered centering and edge law. -/
theorem original_variance (r : Row) :
    varS k r =
      (Asym.mean k r.a r.b r.p - Asym.mean k r.a r.b (Asym.star r.p)) +
      Asym.projection k r.a r.b r.p +
      ∫ ω, residual r.p ω ^ 2 ∂pairLaw r.a r.b k := by
  have hm := total_lp (k := k) r.hp r.hlt r.a r.b
  have hq := total_lp (k := k) (star_pos r) (star_lt r) r.a r.b
  have hi := hm.integrable (by norm_num)
  have hj := hq.integrable (by norm_num)
  rw [variance_eq, original_mean, integral_add, integral_sub hi hj,
    total_mean r.hp r.hlt, total_mean (star_pos r) (star_lt r),
    centered_square r.hp r.hlt r.ha r.hb, add_assoc]
  · exact hi.sub hj
  · exact (hm.sub (memLp_const _)).integrable_sq

end Peaks281.MarkBridge
