import Rank
import CF
import Asym

/-! The independent input sum (3) on the time product law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Peaks281.Input
open Rank Asym

variable {a b k : ℕ} {θ : ℝ}

def wave (k a b : ℕ) (θ t : ℝ) :=
  centered k θ b t - (a / (b : ℝ))⁻¹ * centered k θ a t

def weight : Vertex a b → ℝ
  | .inl _ => 1
  | .inr _ => -((a : ℝ) / b)

def term (k : ℕ) (θ : ℝ) (v : Vertex a b) (t : ℝ) := weight v * wave k a b θ t

def Z (k : ℕ) (θ : ℝ) (v : Vertex a b) (t : Times a b) := term k θ v (t v)

def proj (k a b : ℕ) (θ : ℝ) (t : Times a b) := ∑ v, Z k θ v t

def cap (a b : ℕ) := (1 + (a : ℝ) / b) * (1 + ((a : ℝ) / b)⁻¹)

theorem continuous_wave (k a b : ℕ) (θ : ℝ) : Continuous (wave k a b θ) := by
  unfold wave centered kernel
  fun_prop

theorem continuous_term (k : ℕ) (θ : ℝ) (v : Vertex a b) : Continuous (term k θ v) :=
  continuous_const.mul (continuous_wave k a b θ)

theorem measurable_Z (k : ℕ) (θ : ℝ) (v : Vertex a b) : Measurable (Z k θ v) :=
  (continuous_term k θ v).measurable.comp (measurable_pi_apply v)

theorem independent_Z (k a b : ℕ) (θ : ℝ) :
    iIndepFun (Z k θ) (timesLaw a b) :=
  iIndepFun_pi (μ := fun _ : Vertex a b ↦ clock) (X := term k θ)
    (fun i ↦ (continuous_term k θ i).measurable.aemeasurable)

theorem clock_interval (f : ℝ → ℝ) : (∫ x, f x ∂clock) = ∫ x in (0 : ℝ)..1, f x := by
  rw [clock, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem centered_mean (hk : 0 < k) (hp : 0 < θ) (m : ℕ) :
    (∫ x, centered k θ m x ∂clock) = 0 := by
  rw [clock_interval]
  unfold centered
  rw [intervalIntegral.integral_sub ((kernel_continuous _ _ _).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), kernel_mu hk hp, intervalIntegral.integral_const]
  simp

theorem wave_mean (hk : 0 < k) (hp : 0 < θ) (a b : ℕ) :
    (∫ x, wave k a b θ x ∂clock) = 0 := by
  have hi (m : ℕ) : Integrable (centered k θ m) clock :=
    ((kernel_continuous k θ m).sub continuous_const).integrableOn_Icc
  unfold wave
  rw [integral_sub (hi _) ((hi _).const_mul _), integral_const_mul,
    centered_mean hk hp, centered_mean hk hp, mul_zero, sub_zero]

theorem mean_Z (hk : 0 < k) (hp : 0 < θ) (v : Vertex a b) :
    (∫ t, Z k θ v t ∂timesLaw a b) = 0 := by
  have h := measurePreserving_eval (fun _ : Vertex a b ↦ clock) v
  have he := integral_map h.aemeasurable (continuous_term k θ v).aestronglyMeasurable
  rw [h.map_eq] at he
  change (∫ t, term k θ v (Function.eval v t) ∂(Measure.pi fun _ : Vertex a b ↦ clock)) = 0
  rw [← he]
  unfold term
  rw [integral_const_mul, wave_mean hk hp, mul_zero]

theorem term_bound (hk : 0 < k) (hp : 0 < θ) (hu : θ < 1) (v : Vertex a b) :
    ∀ᵐ t ∂clock, |term k θ v t| ≤ cap a b := by
  have hclock : ∀ᵐ t ∂clock, t ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  filter_upwards [hclock] with t ht
  have hr : 0 ≤ (a : ℝ) / b := by positivity
  have hw : |weight v| ≤ 1 + (a : ℝ) / b := by
    cases v with
    | inl i => simpa [weight] using hr
    | inr j => simp [weight, abs_of_nonneg hr]
  have hn := inv_nonneg.mpr hr
  have hf : |wave k a b θ t| ≤ 1 + ((a : ℝ) / b)⁻¹ := by
    refine (abs_sub _ _).trans (add_le_add (centered_bound hk hp hu b ht.1 ht.2) ?_)
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_of_le_one_right hn (centered_bound hk hp hu a ht.1 ht.2)
  rw [term, abs_mul]
  exact mul_le_mul hw hf (abs_nonneg _) (by positivity)

theorem bound_Z (hk : 0 < k) (hp : 0 < θ) (hu : θ < 1) (v : Vertex a b) :
    ∀ᵐ t ∂timesLaw a b, |Z k θ v t| ≤ cap a b :=
  (measurePreserving_eval (fun _ : Vertex a b ↦ clock) v).quasiMeasurePreserving.ae
    (term_bound hk hp hu v)

theorem memLp_Z (hk : 0 < k) (hp : 0 < θ) (hu : θ < 1) (v : Vertex a b) :
    MemLp (Z k θ v) 2 (timesLaw a b) :=
  MemLp.of_bound (measurable_Z k θ v).aestronglyMeasurable (cap a b)
    (by simpa only [Real.norm_eq_abs] using bound_Z hk hp hu v)

theorem proj_mean (hk : 0 < k) (hp : 0 < θ) (hu : θ < 1) (a b : ℕ) :
    (∫ t, proj k a b θ t ∂timesLaw a b) = 0 := by
  unfold proj
  rw [integral_finsetSum _ (fun i _ ↦ (memLp_Z hk hp hu i).integrable (by norm_num))]
  exact Finset.sum_eq_zero fun i _ ↦ mean_Z hk hp i

theorem var_Z (hk : 0 < k) (hp : 0 < θ) (v : Vertex a b) :
    variance (Z k θ v) (timesLaw a b) = weight v ^ 2 *
      (∫ t in (0 : ℝ)..1, wave k a b θ t ^ 2) := by
  have h := measurePreserving_eval (fun _ : Vertex a b ↦ clock) v
  have hv := h.variance_fun_comp (continuous_term k θ v).measurable.aemeasurable
  refine hv.trans ?_
  unfold term
  rw [variance_const_mul, variance_eq_integral (continuous_wave k a b θ).measurable.aemeasurable,
    wave_mean hk hp, clock_interval]
  simp

theorem sum_var_Z (hk : 0 < k) (hp : 0 < θ) (a b : ℕ) (hb : 0 < b) :
    (∑ v : Vertex a b, variance (Z k θ v) (timesLaw a b)) = projection k a b θ := by
  simp_rw [var_Z hk hp]
  refine Eq.trans ?_ (projection_as_sum hk hp a b hb)
  rw [Fintype.sum_sum_type]
  simp only [weight, one_pow, one_mul, neg_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, wave]
  ring

/-- Exact variance of (3), including its zero-variance special cases. -/
theorem proj_variance (hk : 0 < k) (hp : 0 < θ) (hu : θ < 1) (a b : ℕ) (hb : 0 < b) :
    variance (proj k a b θ) (timesLaw a b) = projection k a b θ := by
  have e : proj k a b θ = ∑ v : Vertex a b, Z k θ v := by
    funext t
    simp only [proj, Finset.sum_apply]
  rw [e]
  exact (IndepFun.variance_sum (fun i _ ↦ memLp_Z hk hp hu i)
    (fun i _ j _ hij ↦ (independent_Z k a b θ).indepFun hij)).trans (sum_var_Z hk hp a b hb)

/-- The input-level application of (16), with an explicit finite-row cap. -/
theorem projection_cf (hk : 0 < k) (r : Row) {L z : ℝ} (hz : |z| ≤ L) :
    ‖charFun ((timesLaw r.a r.b).map (proj k r.a r.b r.p)) (z * √r.p) -
      (Real.exp (-(z ^ 2 * r.p * projection k r.a r.b r.p / 2)) : ℂ)‖ ≤
    (CF.K L (cap r.a r.b) * L ^ 3) * (√r.p) ^ 3 * projection k r.a r.b r.p := by
  have h := CF.equation16 Finset.univ (fun i ↦ (measurable_Z k r.p i).aemeasurable)
    (independent_Z k r.a r.b r.p) (show 0 ≤ cap r.a r.b by unfold cap; positivity)
    (bound_Z hk r.hp r.hlt) (mean_Z hk r.hp) r.hp.le r.hlt.le hz
  rw [sum_var_Z hk r.hp r.a r.b r.hb] at h
  exact h

/-- Integral version for any common upper bound on the coordinate terms. -/
theorem projection_integral_cf (hk : 0 < k) (r : Row) {C L z : ℝ} (hc : cap r.a r.b ≤ C)
    (hz : |z| ≤ L) :
    ‖(∫ t, Complex.exp (((z * √r.p : ℝ) : ℂ) * (proj k r.a r.b r.p t : ℂ) * Complex.I)
        ∂timesLaw r.a r.b) - (Real.exp (-(z ^ 2 * r.p * projection k r.a r.b r.p / 2)) : ℂ)‖ ≤
      (CF.K L C * L ^ 3) * (√r.p) ^ 3 * projection k r.a r.b r.p := by
  have h := CF.equation16_integral Finset.univ (fun i ↦ (measurable_Z k r.p i).aemeasurable)
    (independent_Z k r.a r.b r.p) ((show 0 ≤ cap r.a r.b by unfold cap; positivity).trans hc)
    (fun i ↦ (bound_Z hk r.hp r.hlt i).mono fun _ hi ↦ hi.trans hc)
    (mean_Z hk r.hp) r.hp.le r.hlt.le hz
  rw [sum_var_Z hk r.hp r.a r.b r.hb] at h
  exact h

variable {x : ℕ → Row} {l : ℝ}

theorem regime_asym (hk : 0 < k) (hs : Peaks281.Regime x l) :
    Asym.Regime k (fun i ↦ (x i).a) (fun i ↦ (x i).b) (fun i ↦ (x i).p) l :=
  ⟨hk, fun i ↦ (x i).ha, fun i ↦ (x i).hb, fun i ↦ (x i).hp, fun i ↦ (x i).hlt,
   hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2, hs.2.2.2.2.1, hs.2.2.2.1⟩

theorem cap_limit (hk : 0 < k) (hs : Peaks281.Regime x l) :
    Tendsto (fun i ↦ cap (x i).a (x i).b) atTop (𝓝 ((1 + odds l) * (1 + (odds l)⁻¹))) :=
  have h := regime_asym hk hs
  (h.hratio.const_add 1).mul (h.hinv.const_add 1)

theorem variance_limit (hk : 0 < k) (hs : Peaks281.Regime x l) :
    Tendsto (fun i ↦ (x i).p *
      variance (proj k (x i).a (x i).b (x i).p) (timesLaw (x i).a (x i).b))
      atTop (𝓝 (input k l)) :=
  (regime_asym hk hs).projection_limit.congr fun i ↦
    congrArg ((x i).p * ·) (proj_variance hk (x i).hp (x i).hlt _ _ (x i).hb).symm

theorem cf_error_limit (hk : 0 < k) (hs : Peaks281.Regime x l) (L : ℝ) :
    Tendsto (fun i ↦ (CF.K L (cap (x i).a (x i).b) * L ^ 3) * (√(x i).p) ^ 3 *
      projection k (x i).a (x i).b (x i).p) atTop (𝓝 0) := by
  have h := regime_asym hk hs
  have hc : Continuous (fun c ↦ CF.K L c * L ^ 3) := by
    unfold CF.K CF.cubic CF.quartic
    fun_prop
  have hl := ((hc.continuousAt.tendsto.comp (cap_limit hk hs)).mul
    h.hsmall.sqrt).mul h.projection_limit
  rw [Real.sqrt_zero, mul_zero, zero_mul] at hl
  refine hl.congr fun i ↦ ?_
  simp only [Function.comp_apply]
  rw [pow_succ (√(x i).p) 2, Real.sq_sqrt (x i).hp.le]
  ring

/-- Uniformly over bounded arguments, the input characteristic error vanishes. -/
theorem cf_approx (hk : 0 < k) (hs : Peaks281.Regime x l) {L : ℝ} {z : ℕ → ℝ}
    (hz : ∀ᶠ i in atTop, |z i| ≤ L) :
    Tendsto (fun i ↦
      ‖charFun ((timesLaw (x i).a (x i).b).map (proj k (x i).a (x i).b (x i).p))
        (z i * √(x i).p) -
       (Real.exp (-(z i ^ 2 * (x i).p * projection k (x i).a (x i).b (x i).p / 2)) : ℂ)‖)
      atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hz.mono fun i hi ↦ projection_cf hk (x i) hi) (cf_error_limit hk hs L)

#eval Lean.versionString
#print axioms wave
#print axioms weight
#print axioms term
#print axioms Z
#print axioms proj
#print axioms cap
#print axioms continuous_wave
#print axioms continuous_term
#print axioms measurable_Z
#print axioms independent_Z
#print axioms clock_interval
#print axioms centered_mean
#print axioms wave_mean
#print axioms mean_Z
#print axioms term_bound
#print axioms bound_Z
#print axioms memLp_Z
#print axioms proj_mean
#print axioms var_Z
#print axioms sum_var_Z
#print axioms proj_variance
#print axioms projection_cf
#print axioms projection_integral_cf
#print axioms regime_asym
#print axioms cap_limit
#print axioms variance_limit
#print axioms cf_error_limit
#print axioms cf_approx
end Peaks281.Input
