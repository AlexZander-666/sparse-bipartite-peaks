import Bridge
import Edge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open MeasureTheory ProbabilityTheory Filter Complex
noncomputable section
namespace Peaks281.Combine
open Edge

lemma exp_side {x y : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - Real.exp (-y) ≤ |x-y| :=
  have h1 := Real.add_one_le_exp (x-y)
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-x)).le
  have h3 := mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) (Real.exp_pos (-x)).le
  have h4 := mul_le_of_le_one_left (abs_nonneg (x-y)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  by
    rw [← Real.exp_add, show -x + (x-y) = -y by ring] at h2
    linarith

def gauss (t v : ℝ) := (Real.exp (-(t^2 * v / 2)) : ℂ)

lemma gauss_bound (t : ℝ) {v : ℝ} (hv : 0 ≤ v) : ‖gauss t v‖ ≤ 1 :=
  by
    rw [gauss, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma gauss_diff (t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖gauss t a - gauss t b‖ ≤ t^2 / 2 * |a-b| :=
  calc
  _ = |Real.exp (-(t^2*a/2)) - Real.exp (-(t^2*b/2))| := by
    rw [gauss, gauss, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  _ ≤ |t^2*a/2 - t^2*b/2| := abs_sub_le_iff.mpr
    ⟨exp_side (by positivity), (exp_side (by positivity)).trans_eq (abs_sub_comm _ _)⟩
  _ = _ := by rw [← abs_of_nonneg (show 0 ≤ t^2 / 2 by positivity), ← abs_mul]; ring_nf

lemma phase_diff (t x y : ℝ) : ‖phase t x - phase t y‖ ≤ |t| * |x-y| :=
  have he : phase t x = phase t y * phase t (x-y) := by
    simpa only [sub_zero] using phase_factor t x y 0
  calc
  _ = ‖phase t (x-y) - 1‖ := by
    rw [he, ← mul_sub_one, norm_mul, phase_norm, one_mul]
  _ = ‖cexp (I * ((t * (x-y) : ℝ) : ℂ)) - 1‖ := by
    rw [phase, ← ofReal_mul, mul_comm _ I]
  _ ≤ ‖t * (x-y)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
  _ = _ := by rw [Real.norm_eq_abs, abs_mul]


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma first_moment {X : Ω → ℝ} (h : MemLp X 2 μ) :
    ∫ w, |X w| ∂μ ≤ √(∫ w, (X w)^2 ∂μ) :=
  have he : (fun w => (|X| ^ 2) w) = (fun w => (X w)^2) := funext fun w => sq_abs (X w)
  have hb := (variance_nonneg |X| μ).trans_eq (variance_eq_sub h.abs)
  by
    rw [he] at hb
    exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hb)

lemma phase_int {f g : Ω → ℝ} (t : ℝ) (hf : Measurable f) (hg : Measurable g)
    (h : MemLp (fun w => f w - g w) 2 μ) :
    ‖(∫ w, phase t (f w) ∂μ) - ∫ w, phase t (g w) ∂μ‖ ≤
      |t| * √(∫ w, (f w - g w)^2 ∂μ) :=
  have hc : Continuous (phase t) := by unfold phase; fun_prop
  have hi (x : Ω → ℝ) (hx : Measurable x) : Integrable (fun w => phase t (x w)) μ :=
    Integrable.of_bound (hc.measurable.comp hx).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => (phase_norm _ _).le)
  have ha : Integrable (fun w => |f w - g w|) μ := h.abs.integrable (by norm_num)
  calc
  _ = ‖∫ w, phase t (f w) - phase t (g w) ∂μ‖ :=
    congrArg norm (integral_sub (hi f hf) (hi g hg)).symm
  _ ≤ ∫ w, |t| * |f w - g w| ∂μ :=
    norm_integral_le_of_norm_le (ha.const_mul _) (Eventually.of_forall fun _ => phase_diff _ _ _)
  _ = |t| * (∫ w, |f w - g w| ∂μ) := integral_const_mul _ _
  _ ≤ _ := mul_le_mul_of_nonneg_left (first_moment h) (abs_nonneg _)

abbrev Inp (k : ℕ) (r : Row) := Label r.a r.b × Colors r.a r.b k
abbrev input (k : ℕ) (r : Row) := (labelsLaw r).prod (colorsLaw k r)
def Y (k : ℕ) (r : Row) (w : Inp k r) := M r w.1 w.2 - mean k r
def W (k : ℕ) (r : Row) (w : Inp k r) := Q r w.1 w.2
def eQ (k : ℕ) (r : Row) := ∫ w, W k r w ∂input k r
def vQ (k : ℕ) (r : Row) := variance (W k r) (input k r)
def phi (k : ℕ) (r : Row) (t : ℝ) := ∫ w, phase t (Y k r w) ∂input k r
def mixed (k : ℕ) (r : Row) (t : ℝ) :=
  ∫ w, phase t (Y k r w) * gauss t (W k r w) ∂input k r

variable (k : ℕ) (r : Row)
lemma W_pos (w : Inp k r) : 0 ≤ W k r w :=
  (variance_nonneg _ _).trans_eq (var_count r w.1 w.2)
lemma eQ_pos : 0 ≤ eQ k r := integral_nonneg (W_pos k r)
variable [NeZero k]
lemma input_prob : IsProbabilityMeasure (input k r) := by infer_instance


lemma replace_Q (t : ℝ) : ‖mixed k r t - phi k r t * gauss t (eQ k r)‖ ≤
    t^2 / 2 * √(vQ k r) :=
  have hp (w : Inp k r) :
      ‖phase t (Y k r w) * gauss t (W k r w) - phase t (Y k r w) * gauss t (eQ k r)‖
      ≤ t^2 / 2 * |W k r w - eQ k r| := by
    rw [← mul_sub, norm_mul, phase_norm, one_mul]
    exact gauss_diff t (W_pos k r w) (eQ_pos k r)
  have h : (∫ w, |W k r w - eQ k r| ∂input k r) ≤ √(vQ k r) := by
    rw [vQ, variance_eq_integral Measurable.of_discrete.aemeasurable]
    exact first_moment (X := fun w => W k r w - eQ k r) MemLp.of_discrete
  calc
  _ = ‖mixed k r t - ∫ w, phase t (Y k r w) * gauss t (eQ k r) ∂input k r‖ := by
    rw [integral_mul_const, phi]
  _ ≤ t^2/2 * ∫ w, |W k r w - eQ k r| ∂input k r := integral_err hp
  _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

omit [NeZero k] in
lemma cf_true (z : ℝ) :
    charFun ((law k r).map (scaled k r)) z =
      ∫ w, phase (z * √r.p) (count w - mean k r) ∂law k r := by
  have hc : Continuous (fun x : ℝ => cexp ((z : ℂ) * x * I)) := by fun_prop
  rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable
      hc.aestronglyMeasurable]
  simp only [phase, scaled, ofReal_mul, mul_assoc]

omit [NeZero k] in
lemma cf_edge {L z : ℝ} (hz : |z| ≤ L) :
    ‖charFun ((law k r).map (scaled k r)) z - mixed k r (z * √r.p)‖ ≤
      CF.K L 1 * L^3 * (√r.p)^3 * eQ k r := by
  rw [cf_true, mixed, eQ, input, integral_prod _ Integrable.of_finite,
    integral_prod (W k r) Integrable.of_finite]
  simp only [Y, W, gauss, mul_pow, Real.sq_sqrt r.hp.le]
  exact law_cf r k hz

lemma eq17 {L z : ℝ} (hz : |z| ≤ L) :
    ‖charFun ((law k r).map (scaled k r)) z - phi k r (z * √r.p) * gauss (z * √r.p) (eQ k r)‖ ≤
      CF.K L 1 * L^3 * (√r.p)^3 * eQ k r + (z * √r.p)^2 / 2 * √(vQ k r) :=
  (norm_sub_le_norm_sub_add_norm_sub _ (mixed k r (z * √r.p)) _).trans
    (add_le_add (cf_edge k r hz) (replace_Q k r _))


def projectionVar {ι : Type} [Fintype ι] (μ : Measure Ω) (X : ι → Ω → ℝ) :=
  ∑ i, variance (X i) μ
def total {ι : Type} [Fintype ι] (X : ι → Ω → ℝ) (w : Ω) := ∑ i, X i w

/-- A coupling with the actual input law, a centered independent projection and its
second-moment estimates. No characteristic-function conclusion is part of this definition. -/
def RowEvidence (k : ℕ) (r : Row) (B : ℝ) : Prop :=
  r.p * eQ k r ≤ B ∧ r.p * vQ k r ≤ B ∧
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (u : Ω → Inp k r) (X : Vertex r.a r.b → Ω → ℝ),
    IsProbabilityMeasure μ ∧ Measurable u ∧ μ.map u = input k r ∧
    (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
    (∀ i, ∀ᵐ w ∂μ, |X i w| ≤ B) ∧ (∀ i, ∫ w, X i w ∂μ = 0) ∧
    r.p * projectionVar μ X ≤ B ∧
    Integrable (fun w => (Y k r (u w) - total X w)^2) μ ∧
    (∫ w, (Y k r (u w) - total X w)^2 ∂μ) ≤ B ∧
    |varS k r - (projectionVar μ X + eQ k r)| ≤ B

omit [NeZero k] in
lemma proj_phase {B : ℝ} (t : ℝ) {u : Ω → Inp k r} {X : Vertex r.a r.b → Ω → ℝ}
    (hu : Measurable u) (hm : μ.map u = input k r) (hx : ∀ i, Measurable (X i))
    (hi : Integrable (fun w => (Y k r (u w) - total X w)^2) μ)
    (hr : (∫ w, (Y k r (u w) - total X w)^2 ∂μ) ≤ B) :
    ‖phi k r t - ∫ w, phase t (total X w) ∂μ‖ ≤ |t| * √B :=
  have h₁ : Measurable (fun w => Y k r (u w)) := (Measurable.of_discrete (f := Y k r)).comp hu
  have h₂ : Measurable (total X) := Finset.measurable_fun_sum _ (fun i _ => hx i)
  have h := (memLp_two_iff_integrable_sq (h₁.sub h₂).aestronglyMeasurable).mpr hi
  calc
  _ = ‖(∫ w, phase t (Y k r (u w)) ∂μ) - ∫ w, phase t (total X w) ∂μ‖ := by
    rw [phi, ← hm, integral_map hu.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  _ ≤ _ := (phase_int t h₁ h₂ h).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (abs_nonneg _))

lemma proj_cf {B L z : ℝ} (hb : 0 ≤ B) (hz : |z| ≤ L)
    {X : Vertex r.a r.b → Ω → ℝ}
    (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hbnd : ∀ i, ∀ᵐ w ∂μ, |X i w| ≤ B) (h₀ : ∀ i, ∫ w, X i w ∂μ = 0) :
    ‖(∫ w, phase (z * √r.p) (total X w) ∂μ) - gauss (z * √r.p) (projectionVar μ X)‖ ≤
      CF.K L B * L^3 * (√r.p)^3 * projectionVar μ X := by
  simp only [gauss, mul_pow, Real.sq_sqrt r.hp.le]
  exact CF.equation16_integral Finset.univ (fun i => (hx i).aemeasurable)
    hi hb hbnd h₀ r.hp.le r.hlt.le hz

lemma gauss_add (t a b : ℝ) : gauss t a * gauss t b = gauss t (a+b) := by
  rw [gauss, gauss, gauss, ← ofReal_mul, ← Real.exp_add]
  ring_nf

omit [NeZero k] in
lemma delta_eq (z : ℝ) : delta k r z =
    charFun ((law k r).map (scaled k r)) z - gauss (z * √r.p) (varS k r) := by
  simp only [delta, gauss, mul_pow, Real.sq_sqrt r.hp.le, ofReal_exp, ofReal_neg,
    ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat]
  ring_nf


lemma K_pos {L C : ℝ} (hl : 0 ≤ L) (hc : 0 ≤ C) : 0 ≤ CF.K L C := by
  unfold CF.K CF.cubic CF.quartic
  positivity

lemma scale_cube {a B v : ℝ} (ha : 0 ≤ a) (h : r.p * v ≤ B) :
    a * (√r.p)^3 * v ≤ a * B * √r.p :=
  calc
  _ = a * (r.p * v) * √r.p := by rw [pow_succ, Real.sq_sqrt r.hp.le]; ring
  _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ha) (Real.sqrt_nonneg _)

lemma scale_sigma {L z v B : ℝ} (hz : |z| ≤ L) (h : r.p * v ≤ B) :
    (z * √r.p)^2 / 2 * √v ≤ (L^2 / 2 * √B) * √r.p :=
  calc
  _ = z^2 / 2 * √(r.p * v) * √r.p := by
    rw [Real.sqrt_mul r.hp.le]; ring
  _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
    (div_le_div_of_nonneg_right (CF.sq_bound hz) (by norm_num))
    (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (by positivity)) (Real.sqrt_nonneg _)

lemma scale_phase {L z B : ℝ} (hz : |z| ≤ L) :
    |z * √r.p| * √B ≤ (L * √B) * √r.p :=
  calc
  _ = |z| * √B * √r.p := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
  _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

lemma scale_var {L z a b B : ℝ} (hz : |z| ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |b-a| ≤ B) :
    ‖gauss (z * √r.p) a - gauss (z * √r.p) b‖ ≤ (L^2 / 2 * B) * √r.p :=
  have hb' := (abs_nonneg _).trans h
  have hp : r.p ≤ √r.p := Real.le_sqrt_of_sq_le (by nlinarith [r.hp, r.hlt])
  calc
  _ ≤ (z * √r.p)^2 / 2 * |a-b| := gauss_diff _ ha hb
  _ = (z^2 / 2 * |b-a|) * r.p := by rw [mul_pow, Real.sq_sqrt r.hp.le, abs_sub_comm a b]; ring
  _ ≤ _ := mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (CF.sq_bound hz)
    (by norm_num)) h (abs_nonneg _) (by positivity)) hp r.hp.le (by positivity)

def C1 (L B : ℝ) := CF.K L 1 * L^3 * B + L^2 / 2 * √B
def C2 (L B : ℝ) := L * √B + CF.K L B * L^3 * B
def cost (L B : ℝ) := C1 L B + C2 L B + L^2 / 2 * B

lemma edge_error {B L z : ℝ} (hz : |z| ≤ L) (he : r.p * eQ k r ≤ B)
    (hv : r.p * vQ k r ≤ B) :
    ‖charFun ((law k r).map (scaled k r)) z - phi k r (z * √r.p) * gauss (z * √r.p) (eQ k r)‖
      ≤ C1 L B * √r.p :=
  have hl := (abs_nonneg z).trans hz
  have hk := mul_nonneg (K_pos hl zero_le_one) (pow_nonneg hl 3)
  by
    rw [C1, add_mul]
    exact (eq17 k r hz).trans (add_le_add (scale_cube r hk he) (scale_sigma r hz hv))

omit [NeZero k] in
lemma input_error {B L z : ℝ} (hb : 0 ≤ B) (hz : |z| ≤ L)
    {u : Ω → Inp k r} {X : Vertex r.a r.b → Ω → ℝ}
    (hu : Measurable u) (hm : μ.map u = input k r) (hx : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hbnd : ∀ i, ∀ᵐ w ∂μ, |X i w| ≤ B)
    (h₀ : ∀ i, ∫ w, X i w ∂μ = 0) (hv : r.p * projectionVar μ X ≤ B)
    (hiR : Integrable (fun w => (Y k r (u w) - total X w)^2) μ)
    (hr : (∫ w, (Y k r (u w) - total X w)^2 ∂μ) ≤ B) :
    ‖phi k r (z * √r.p) - gauss (z * √r.p) (projectionVar μ X)‖ ≤ C2 L B * √r.p :=
  have hl := (abs_nonneg z).trans hz
  have hk := mul_nonneg (K_pos hl hb) (pow_nonneg hl 3)
  have hp := (proj_phase k r (z * √r.p) hu hm hx hiR hr).trans (scale_phase r hz)
  have hq := (proj_cf r hb hz hx hi hbnd h₀).trans (scale_cube r hk hv)
  by
    rw [C2, add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hp hq)


lemma row_bound {B L z : ℝ} (hb : 0 ≤ B) (hz : |z| ≤ L) (ev : RowEvidence k r B) :
    ‖delta k r z‖ ≤ cost L B * √r.p := by
  obtain ⟨he,hv,Ω,m,μ,u,X,hμ,hu,hm,hx,hi,hbnd,h₀,hp,hiR,hr,hvar⟩ := ev
  let t := z * √r.p
  let a := projectionVar μ X
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => variance_nonneg (X i) μ)
  have hb' : 0 ≤ varS k r := variance_nonneg _ _
  have hs : ‖phi k r t * gauss t (eQ k r) - gauss t (a + eQ k r)‖ ≤ C2 L B * √r.p := by
    rw [← gauss_add, ← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (gauss_bound _ (eQ_pos k r))).trans
      (input_error k r hb hz hu hm hx hi hbnd h₀ hp hiR hr)
  have hE := edge_error k r hz he hv
  have hG := scale_var r hz (add_nonneg ha (eQ_pos k r)) hb' hvar
  rw [delta_eq, cost, add_mul, add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hE hs)) hG)

def ModelBounds : Prop :=
  ∀ (k : ℕ) [NeZero k] (x : ℕ → Row) (l : ℝ), Regime x l →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, RowEvidence k (x i) B

theorem cf_of_model (h : ModelBounds) : CFBridge := by
  intro k _ x l hr L _
  obtain ⟨B,hb,he⟩ := h k x l hr
  exact ⟨cost L B, he.mono fun i hi z hz => row_bound k (x i) hb hz hi⟩

theorem assemble_model (hv : FiniteBounds) (h : ModelBounds) : Goal281 :=
  assemble hv (cf_of_model h)

#check eq17
#check row_bound
#print RowEvidence
#print ModelBounds
#print axioms phase_int
#print axioms replace_Q
#print axioms eq17
#print axioms proj_phase
#print axioms proj_cf
#print axioms row_bound
#print axioms cf_of_model
#print axioms assemble_model
#eval Lean.versionString
end Peaks281.Combine
end
