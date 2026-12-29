import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform characteristic-function comparison for independent, bounded, centered laws.
The constants in the Taylor estimates are deliberately non-sharp. -/
open ProbabilityTheory MeasureTheory Complex
noncomputable section
namespace Peaks281.CF

def poly (t x : ℝ) : ℂ :=
  1 + (t * I) * (x : ℂ) + (-(t : ℂ)^2 / 2) * ((x^2 : ℝ) : ℂ)

def rate (t : ℝ) : ℂ := -(t : ℂ)^2 / 2

lemma poly_eq (t x : ℝ) :
    ∑ m ∈ Finset.range 3, ((t : ℂ) * x * I)^m / (m.factorial : ℂ) = poly t x :=
  calc
  _ = 1 + ((t : ℂ) * x * I) + ((t : ℂ) * x * I)^2 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  _ = poly t x := by
    simp only [poly, ofReal_pow, mul_pow, I_sq]
    ring

lemma poly_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ)
    (h : Integrable (fun x : ℝ => x) μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hmean : ∫ x, x ∂μ = 0) :
    ∫ x, poly t x ∂μ = 1 + rate t * ((∫ x, x^2 ∂μ : ℝ) : ℂ) :=
  have h₁ : Integrable (fun x : ℝ => (t * I) * (x : ℂ)) μ :=
    (h.ofReal (𝕜 := ℂ)).const_mul _
  have h₃ : Integrable (fun x : ℝ => rate t * ((x^2 : ℝ) : ℂ)) μ :=
    (h₂.ofReal (𝕜 := ℂ)).const_mul _
  have h₀ : Integrable (fun _ : ℝ => (1 : ℂ)) μ := integrable_const _
  calc
  _ = (∫ x : ℝ, (1 : ℂ) + (t * I) * (x : ℂ) ∂μ) +
      (∫ x : ℝ, rate t * ((x^2 : ℝ) : ℂ) ∂μ) :=
    integral_add (h₀.add h₁) h₃
  _ = _ := by
    rw [integral_add h₀ h₁, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_complex_ofReal, hmean, ofReal_zero, mul_zero,
      add_zero, integral_const_mul, integral_complex_ofReal]

lemma mul_step (a b c d : ℂ) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ + ‖b - d‖ :=
  calc
  _ ≤ ‖a * b - c * b‖ + ‖c * b - c * d‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  _ = ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
  _ ≤ _ := add_le_add (mul_le_of_le_one_right (norm_nonneg _) hb)
    (mul_le_of_le_one_left (norm_nonneg _) hc)

lemma telescope {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ :=
  letI := Classical.decEq ι
  Finset.induction_on s (by simp) fun i u hi ih =>
    have hp : ‖∏ j ∈ u, f j‖ ≤ 1 :=
      (norm_prod u f).trans_le (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hf j))
    calc
    _ = ‖f i * (∏ j ∈ u, f j) - g i * ∏ j ∈ u, g j‖ := by rw [Finset.prod_insert hi, Finset.prod_insert hi]
    _ ≤ ‖f i - g i‖ + ‖(∏ j ∈ u, f j) - ∏ j ∈ u, g j‖ := mul_step _ _ _ _ hp (hg i)
    _ ≤ ‖f i - g i‖ + ∑ j ∈ u, ‖f j - g j‖ := add_le_add le_rfl ih
    _ = _ := by rw [Finset.sum_insert hi]

def cubic (L C : ℝ) := C * Real.exp (L * C)

lemma exp_cubic {L C t x : ℝ} (ht : |t| ≤ L) (hx : |x| ≤ C) :
    ‖cexp ((t : ℂ) * x * I) - poly t x‖ ≤ cubic L C * |t|^3 * x^2 :=
  have htx := mul_le_mul ht hx (abs_nonneg _) ((abs_nonneg t).trans ht)
  have hn : ‖(t : ℂ) * x * I‖ = |t| * |x| := by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
  _ ≤ ‖(t : ℂ) * x * I‖^3 * Real.exp ‖(t : ℂ) * x * I‖ :=
    (poly_eq t x) ▸ Complex.norm_exp_sub_sum_le_norm_mul_exp ((t : ℂ) * x * I) 3
  _ = |x| * Real.exp (|t| * |x|) * |t|^3 * x^2 := by
    rw [hn, mul_pow, pow_succ |x| 2, sq_abs]
    ring
  _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hx (Real.exp_le_exp.mpr htx) (Real.exp_pos _).le ((abs_nonneg _).trans hx))
    (pow_nonneg (abs_nonneg _) _)) (sq_nonneg _)


def moment (μ : Measure ℝ) := ∫ x, x^2 ∂μ

lemma sq_bound {x C : ℝ} (h : |x| ≤ C) : x^2 ≤ C^2 :=
  (sq_abs x).symm.trans_le (pow_le_pow_left₀ (abs_nonneg x) h 2)

lemma sq_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ] {C : ℝ}
    (hx : ∀ᵐ x ∂μ, |x| ≤ C) : Integrable (fun x : ℝ => x^2) μ :=
  Integrable.of_bound (continuous_id.pow 2).aestronglyMeasurable (C^2)
    (hx.mono fun x h => (Real.norm_eq_abs _).trans_le
      ((abs_of_nonneg (sq_nonneg x)).trans_le (sq_bound h)))

lemma moment_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ] {C : ℝ}
    (hx : ∀ᵐ x ∂μ, |x| ≤ C) : 0 ≤ moment μ ∧ moment μ ≤ C^2 :=
  ⟨integral_nonneg (fun x => sq_nonneg x),
    (integral_mono_ae (sq_integrable hx) (integrable_const (C^2))
      (hx.mono fun _ h => sq_bound h)).trans_eq (by simp)⟩

lemma cf_cubic {μ : Measure ℝ} [IsProbabilityMeasure μ] {C L t : ℝ}
    (hx : ∀ᵐ x ∂μ, |x| ≤ C) (hmean : ∫ x, x ∂μ = 0) (ht : |t| ≤ L) :
    ‖charFun μ t - (1 + rate t * (moment μ : ℂ))‖ ≤ cubic L C * |t|^3 * moment μ :=
  have h : Integrable (fun x : ℝ => x) μ := Integrable.of_bound
    continuous_id.aestronglyMeasurable C (hx.mono fun _ h => (Real.norm_eq_abs _).trans_le h)
  have h₂ := sq_integrable hx
  have hc : Continuous (fun x : ℝ => cexp ((t : ℂ) * x * I)) := by fun_prop
  have hcf : Integrable (fun x : ℝ => cexp ((t : ℂ) * x * I)) μ :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x =>
      le_of_eq (by rw [← ofReal_mul, norm_exp_ofReal_mul_I]))
  have hi : Integrable (poly t) μ :=
    ((integrable_const (1 : ℂ)).add ((h.ofReal (𝕜 := ℂ)).const_mul (t * I))).add
        ((h₂.ofReal (𝕜 := ℂ)).const_mul (rate t))
  calc
  _ = ‖∫ x, cexp ((t : ℂ) * x * I) - poly t x ∂μ‖ := by
    rw [integral_sub hcf hi, poly_integral μ t h h₂ hmean, charFun_apply_real, moment]
  _ ≤ ∫ x, cubic L C * |t|^3 * x^2 ∂μ :=
    norm_integral_le_of_norm_le (h₂.const_mul _) (hx.mono fun _ h => exp_cubic ht h)
  _ = _ := integral_const_mul _ _


def quartic (L C : ℝ) := L * C^2 * Real.exp (L^2 * C^2 / 2) / 4

lemma rate_cast (t v : ℝ) : rate t * v = ((-(t^2 * v / 2) : ℝ) : ℂ) := by
  simp only [rate, ofReal_neg, ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat]
  ring

lemma gauss_norm (t : ℝ) {v : ℝ} (hv : 0 ≤ v) : ‖cexp (rate t * v)‖ ≤ 1 :=
  calc
  _ = Real.exp (-(t^2 * v / 2)) := by rw [rate_cast, norm_exp, ofReal_re]
  _ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma exp_linear (w : ℂ) : ‖1 + w - cexp w‖ ≤ ‖w‖^2 * Real.exp ‖w‖ :=
  calc
  _ = ‖cexp w - ∑ m ∈ Finset.range 2, w^m / (m.factorial : ℂ)‖ := by
    simp [norm_sub_rev (1 + w), Finset.sum_range_succ, Nat.factorial]
  _ ≤ _ := Complex.norm_exp_sub_sum_le_norm_mul_exp w 2

lemma gauss_cubic {C L t v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ C^2) (ht : |t| ≤ L) :
    ‖1 + rate t * v - cexp (rate t * v)‖ ≤ quartic L C * |t|^3 * v :=
  have ht' := (abs_nonneg t).trans ht
  have htv := mul_le_mul ht hv' hv ht'
  have he := div_le_div_of_nonneg_right
    (mul_le_mul (sq_bound ht) hv' hv (sq_nonneg L)) (show (0:ℝ) ≤ 2 by norm_num)
  have hn : ‖rate t * v‖ = t^2 * v / 2 := by
    rw [rate_cast, norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  calc
  _ ≤ ‖rate t * v‖^2 * Real.exp ‖rate t * v‖ := exp_linear _
  _ = |t| * v * Real.exp (t^2 * v / 2) * (|t|^3 * v / 4) := by
    rw [hn, ← sq_abs t]
    ring
  _ ≤ L * C^2 * Real.exp (L^2 * C^2 / 2) * (|t|^3 * v / 4) :=
    mul_le_mul_of_nonneg_right (mul_le_mul htv (Real.exp_le_exp.mpr he)
      (Real.exp_pos _).le (by positivity)) (by positivity)
  _ = _ := by unfold quartic; ring


def K (L C : ℝ) := cubic L C + quartic L C

lemma single {μ : Measure ℝ} [IsProbabilityMeasure μ] {C L t : ℝ}
    (hx : ∀ᵐ x ∂μ, |x| ≤ C) (hmean : ∫ x, x ∂μ = 0) (ht : |t| ≤ L) :
    ‖charFun μ t - cexp (rate t * moment μ)‖ ≤ K L C * |t|^3 * moment μ :=
  have hv := moment_bounds hx
  calc
  _ ≤ ‖charFun μ t - (1 + rate t * moment μ)‖ +
      ‖1 + rate t * moment μ - cexp (rate t * moment μ)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  _ ≤ cubic L C * |t|^3 * moment μ + quartic L C * |t|^3 * moment μ :=
    add_le_add (cf_cubic hx hmean ht) (gauss_cubic hv.1 hv.2 ht)
  _ = _ := by rw [K, add_mul, add_mul]

lemma product {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] {C L t : ℝ}
    (hx : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ C) (hmean : ∀ i, ∫ x, x ∂μ i = 0)
    (ht : |t| ≤ L) :
    ‖(∏ i ∈ s, charFun (μ i) t) - cexp (rate t * ((∑ i ∈ s, moment (μ i) : ℝ) : ℂ))‖
      ≤ K L C * |t|^3 * ∑ i ∈ s, moment (μ i) :=
  calc
  _ = ‖(∏ i ∈ s, charFun (μ i) t) - ∏ i ∈ s, cexp (rate t * moment (μ i))‖ := by
    rw [ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  _ ≤ ∑ i ∈ s, ‖charFun (μ i) t - cexp (rate t * moment (μ i))‖ :=
    telescope s _ _ (fun _ => norm_charFun_le_one _) (fun i =>
      gauss_norm _ (moment_bounds (hx i)).1)
  _ ≤ ∑ i ∈ s, K L C * |t|^3 * moment (μ i) :=
    Finset.sum_le_sum (fun i _ => single (hx i) (hmean i) ht)
  _ = _ := by rw [Finset.mul_sum]

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma independent (s : Finset ι) {Z : ι → Ω → ℝ}
    (hm : ∀ i, AEMeasurable (Z i) P) (hi : iIndepFun Z P)
    {C L t : ℝ} (hx : ∀ i, ∀ᵐ ω ∂P, |Z i ω| ≤ C)
    (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0) (ht : |t| ≤ L) :
    ‖charFun (P.map (fun ω => ∑ i ∈ s, Z i ω)) t -
      cexp (rate t * ((∑ i ∈ s, variance (Z i) P : ℝ) : ℂ))‖
      ≤ K L C * |t|^3 * ∑ i ∈ s, variance (Z i) P :=
  let μ := fun i => P.map (Z i)
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => Measure.isProbabilityMeasure_map (hm i)
  have hμ : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ C := fun i =>
    (ae_map_iff (hm i) (p := fun x => |x| ≤ C)
      (measurableSet_le continuous_abs.measurable measurable_const)).mpr (hx i)
  have h₀ : ∀ i, ∫ x, x ∂μ i = 0 := fun i =>
    (integral_map (hm i) (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable).trans (hmean i)
  have hv : ∀ i, moment (μ i) = variance (Z i) P := fun i =>
    (integral_map (hm i) (f := fun x : ℝ => x^2) (continuous_id.pow 2).aestronglyMeasurable).trans
      (variance_of_integral_eq_zero (hm i) (hmean i)).symm
  have hs : (∑ i ∈ s, moment (μ i)) = ∑ i ∈ s, variance (Z i) P :=
    Finset.sum_congr rfl (fun i _ => hv i)
  have hcf : charFun (P.map (fun ω => ∑ i ∈ s, Z i ω)) t = ∏ i ∈ s, charFun (μ i) t :=
    (congrFun (iIndepFun.charFun_map_fun_finsetSum_eq_prod (fun i _ => hm i)
      (hi.restrict s)) t).trans (Finset.prod_apply _ _ _)
  by rw [hcf, ← hs]; exact product s μ hμ h₀ ht


/-- Equation (16), uniformly for |z| ≤ L. The factor (√p)^3 equals p^(3/2). -/
theorem equation16 (s : Finset ι) {Z : ι → Ω → ℝ}
    (hm : ∀ i, AEMeasurable (Z i) P) (hi : iIndepFun Z P)
    {C L p z : ℝ} (hC : 0 ≤ C) (hx : ∀ i, ∀ᵐ ω ∂P, |Z i ω| ≤ C)
    (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0) (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : |z| ≤ L) :
    ‖charFun (P.map (fun ω => ∑ i ∈ s, Z i ω)) (z * √p) -
      (Real.exp (-(z^2 * p * (∑ i ∈ s, variance (Z i) P) / 2)) : ℂ)‖
      ≤ (K L C * L^3) * (√p)^3 * ∑ i ∈ s, variance (Z i) P :=
  have hL := (abs_nonneg z).trans hz
  have ha : |z * √p| = |z| * √p := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have ht : |z * √p| ≤ L := ha.trans_le
    ((mul_le_of_le_one_right (abs_nonneg z) (Real.sqrt_le_one.mpr hp')).trans hz)
  have hk : 0 ≤ K L C := by unfold K cubic quartic; positivity
  have hs : 0 ≤ ∑ i ∈ s, variance (Z i) P := Finset.sum_nonneg (fun _ _ => variance_nonneg _ _)
  calc
  _ ≤ K L C * |z * √p|^3 * ∑ i ∈ s, variance (Z i) P := by
    simpa only [rate_cast, mul_pow, Real.sq_sqrt hp, ofReal_exp] using
      independent s hm hi hx hmean ht
  _ ≤ K L C * (L * √p)^3 * ∑ i ∈ s, variance (Z i) P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (ha.trans_le (mul_le_mul_of_nonneg_right hz
        (Real.sqrt_nonneg _))) 3) hk) hs
  _ = _ := by rw [mul_pow, ← mul_assoc]

/-- Equation (16) with the expectation over the original probability space. -/
theorem equation16_integral (s : Finset ι) {Z : ι → Ω → ℝ}
    (hm : ∀ i, AEMeasurable (Z i) P) (hi : iIndepFun Z P)
    {C L p z : ℝ} (hC : 0 ≤ C) (hx : ∀ i, ∀ᵐ ω ∂P, |Z i ω| ≤ C)
    (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0) (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : |z| ≤ L) :
    ‖(∫ ω, cexp (((z * √p : ℝ) : ℂ) * (↑(∑ i ∈ s, Z i ω) : ℂ) * I) ∂P) -
      (Real.exp (-(z^2 * p * (∑ i ∈ s, variance (Z i) P) / 2)) : ℂ)‖
      ≤ (K L C * L^3) * (√p)^3 * ∑ i ∈ s, variance (Z i) P :=
  have hm' : AEMeasurable (fun ω => ∑ i ∈ s, Z i ω) P :=
    s.aemeasurable_fun_sum (fun i _ => hm i)
  have hc : Continuous (fun x : ℝ => cexp (((z * √p : ℝ) : ℂ) * x * I)) := by fun_prop
  by
    simpa only [charFun_apply_real, integral_map hm' hc.aestronglyMeasurable] using
      equation16 s hm hi hC hx hmean hp hp' hz

#check equation16
#check equation16_integral
#print axioms equation16_integral
#print axioms telescope
#print axioms single
#print axioms product
#print axioms independent
#print axioms equation16
#eval Lean.versionString
end Peaks281.CF
end
