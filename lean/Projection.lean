import Asym
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open MeasureTheory Set
open scoped unitInterval
open Peaks281.Asym
namespace Peaks281.Proj

abbrev Mark (k : ℕ) := I × Fin k

def colors (k : ℕ) [NeZero k] : Measure (Fin k) := (PMF.uniformOfFintype (Fin k)).toMeasure
def law (k : ℕ) [NeZero k] : Measure (Mark k) := volume.prod (colors k)

variable {k : ℕ} [NeZero k]

instance colorsProb : IsProbabilityMeasure (colors k) := by unfold colors; infer_instance
instance lawProb : IsProbabilityMeasure (law k) := by unfold law; infer_instance

theorem col_mass (c : Fin k) : (colors k).real {c} = (k : ℝ)⁻¹ := by
  simp only [Measure.real, colors, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]

def before (x : Mark k) : Set (Mark k) := Iio x.1 ×ˢ {x.2}
def after (y : Mark k) : Set (Mark k) := Ioi y.1 ×ˢ {y.2}
def L (θ : ℝ) (x y : Mark k) : ℝ :=
  1 - θ * (before x).indicator (fun _ ↦ (1 : ℝ)) y

omit [NeZero k] in
theorem before_meas (x : Mark k) : MeasurableSet (before x) :=
  measurableSet_Iio.prod (measurableSet_singleton _)
omit [NeZero k] in
theorem after_meas (x : Mark k) : MeasurableSet (after x) :=
  measurableSet_Ioi.prod (measurableSet_singleton _)

omit [NeZero k] in
theorem L_eq (θ : ℝ) (x y : Mark k) :
    L θ x y = if y.1 < x.1 ∧ y.2 = x.2 then 1-θ else 1 := by
  simp [L, before, Set.indicator, mul_ite, sub_ite]

theorem before_mass (x : Mark k) : (law k).real (before x) = (x.1 : ℝ) / k := by
  rw [Measure.real, law, before, Measure.prod_prod, ENNReal.toReal_mul, unitInterval.volume_Iio,
    ENNReal.toReal_ofReal x.1.property.1, ← Measure.real, col_mass, div_eq_mul_inv]

theorem pair_mass (x z : Mark k) :
    (law k).real (before x ∩ before z) =
      if x.2 = z.2 then min (x.1 : ℝ) z.1 / k else 0 := by
  by_cases he : x.2 = z.2
  · have hs : before x ∩ before z = before (min x.1 z.1, x.2) := by
      ext y; simp [before, he, and_assoc, and_left_comm, and_comm]
    rw [hs, before_mass, if_pos he]
    rfl
  · have hs : before x ∩ before z = ∅ := by
      ext y; simp [before]; grind
    rw [hs, measureReal_empty, if_neg he]

theorem unit_integral (f : ℝ → ℝ) :
    (∫ t : I, f t) = ∫ t in (0 : ℝ)..1, f t := by
  rw [unitInterval.volume_def, integral_subtype_comap measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

theorem unit_tail (f : ℝ → ℝ) (s : I) :
    (∫ t : I in Ioi s, f t) = ∫ t in (s : ℝ)..1, f t := by
  have hi : Ioi (s : ℝ) ∩ Icc 0 1 = Ioc (s : ℝ) 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    grind [s.property]
  rw [← integral_indicator measurableSet_Ioi,
    show (Ioi s).indicator (fun x : I ↦ f x) =
      (fun x : I ↦ (Ioi (s : ℝ)).indicator f (x : ℝ)) by
        ext x; simp only [Set.indicator, mem_Ioi]; rfl,
    unitInterval.volume_def, integral_subtype_comap measurableSet_Icc,
    integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    hi, intervalIntegral.integral_of_le s.property.2]

omit [NeZero k] in
theorem measurable_L (θ : ℝ) : Measurable (Function.uncurry (L (k:=k) θ)) := by
  change Measurable (fun z : Mark k × Mark k ↦ L θ z.1 z.2)
  simp only [L_eq]
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))

omit [NeZero k] in
theorem L_bounds {θ : ℝ} (hθ : 0 < θ) (h1 : θ < 1) (x y : Mark k) :
    0 ≤ L θ x y ∧ L θ x y ≤ 1 := by
  rw [L_eq]
  split <;> constructor <;> linarith

def W (θ : ℝ) (x z : Mark k) : ℝ := ∫ y, L θ x y * L θ z y ∂law k

theorem L_integral (θ : ℝ) (x : Mark k) :
    (∫ y, L θ x y ∂law k) = 1 - θ/k * (x.1 : ℝ) := by
  unfold L
  rw [integral_sub (integrable_const _) (((integrable_const _).indicator
    (before_meas x)).const_mul _), integral_const_mul, integral_indicator (before_meas x),
    setIntegral_const, before_mass]
  simp
  ring

theorem pair_integral (θ : ℝ) (x z : Mark k) :
    W θ x z = 1 - θ * ((x.1 : ℝ) / k) - θ * ((z.1 : ℝ) / k) +
      θ^2 * (if x.2 = z.2 then min (x.1 : ℝ) z.1 / k else 0) := by
  let F (u : Mark k) := (before u).indicator (fun _ ↦ (1:ℝ))
  let G := (before x ∩ before z).indicator (fun _ ↦ (1:ℝ))
  have hi (u : Mark k) : Integrable (F u) (law k) :=
    (integrable_const _).indicator (before_meas u)
  have hj : Integrable G (law k) :=
    (integrable_const _).indicator ((before_meas x).inter (before_meas z))
  have he (y : Mark k) : L θ x y * L θ z y =
      1 - θ * F x y - θ * F z y + θ^2 * G y := by
    by_cases hx : y ∈ before x <;> by_cases hz : y ∈ before z <;>
      simp [L, F, G, Set.indicator, hx, hz]; ring
  unfold W
  simp_rw [he]
  rw [integral_add, integral_sub, integral_sub, integral_const_mul,
    integral_const_mul, integral_const_mul]
  · unfold F G
    rw [integral_indicator (before_meas x), integral_indicator (before_meas z),
      integral_indicator ((before_meas x).inter (before_meas z)), setIntegral_const,
      setIntegral_const, setIntegral_const, before_mass, before_mass, pair_mass]
    simp
  all_goals
    first
    | exact integrable_const _
    | exact (hi _).const_mul _
    | exact hj.const_mul _
    | exact (integrable_const _).sub ((hi _).const_mul _)
    | exact ((integrable_const _).sub ((hi _).const_mul _)).sub ((hi _).const_mul _)

def V0 (θ : ℝ) (x z : Mark k) : ℝ :=
  (1 - θ/k * (x.1 : ℝ)) * (1 - θ/k * (z.1 : ℝ))

def D (θ : ℝ) (x z : Mark k) : ℝ :=
  θ^2 * ((if x.2 = z.2 then min (x.1 : ℝ) z.1 / k else 0) -
    (x.1 : ℝ) * (z.1 : ℝ) / (k : ℝ)^2)

theorem W_formula (θ : ℝ) (x z : Mark k) : W θ x z = V0 θ x z + D θ x z := by
  rw [pair_integral]
  unfold V0 D
  ring

theorem first_coordinate (f : ℝ → ℝ) :
    (∫ x : Mark k, f x.1 ∂law k) = ∫ t in (0 : ℝ)..1, f t := by
  have h := integral_prod_mul (μ := (volume : Measure I)) (ν := colors k)
    (fun t : I ↦ f t) (fun _ ↦ (1:ℝ))
  simpa [law, unit_integral] using h

theorem tail_coordinate (f : ℝ → ℝ) (y : Mark k) :
    (∫ x in after y, f x.1 ∂law k) =
      (∫ t in (y.1 : ℝ)..1, f t) * (k : ℝ)⁻¹ := by
  have h := setIntegral_prod_mul (μ := (volume : Measure I)) (ν := colors k)
    (fun t : I ↦ f t) (fun _ ↦ (1:ℝ)) (Ioi y.1) {y.2}
  simpa only [mul_one, smul_eq_mul, law, after, setIntegral_const, col_mass, unit_tail] using h

theorem kernel_int {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (m : ℕ) :
    Integrable (fun x : Mark k ↦ kernel k θ m x.1) (law k) :=
  Integrable.of_bound ((kernel_continuous _ _ _).measurable.comp
    (measurable_subtype_coe.comp measurable_fst)).aestronglyMeasurable 1
    (ae_of_all _ (fun x ↦ by
      have hb := kernel_base (NeZero.pos k) ht ht1 x.1.property.1 x.1.property.2
      rw [kernel, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hb.1 m)]
      exact pow_le_one₀ hb.1 hb.2))

theorem single_raw {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    (m : ℕ) (y : Mark k) :
    (∫ x, L θ x y * kernel k θ m x.1 ∂law k) =
      mu k θ m - θ * ((∫ t in (y.1 : ℝ)..1, kernel k θ m t) * (k:ℝ)⁻¹) := by
  have he (x : Mark k) : L θ x y * kernel k θ m x.1 =
      kernel k θ m x.1 - θ * (after y).indicator (fun z ↦ kernel k θ m z.1) x := by
    rw [L_eq]
    simp only [Set.indicator, after, mem_prod, mem_Ioi, mem_singleton_iff]
    simp only [eq_comm (a := x.2) (b := y.2)]
    split <;> ring
  simp_rw [he]
  rw [integral_sub (kernel_int ht ht1 m) (((kernel_int ht ht1 m).indicator
    (after_meas y)).const_mul _), integral_const_mul, integral_indicator (after_meas y),
    tail_coordinate (kernel k θ m), first_coordinate (kernel k θ m),
    kernel_mu (NeZero.pos k) ht]

theorem single_projection_succ {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    (m : ℕ) (y : Mark k) :
    (∫ x, L θ x y * kernel k θ m x.1 ∂law k) =
      mu k θ (m+1) - centered k θ (m+1) y.1 / (m+1 : ℝ) := by
  have hk := NeZero.pos k
  rw [single_raw ht ht1, kernel_integral hk ht]
  simp only [centered, kernel, mu, Nat.cast_add_one, mul_one]
  rw [pow_succ _ (m+1)]
  field_simp
  ring

theorem single_projection {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    {b : ℕ} (hb : 0 < b) (y : Mark k) :
    (∫ x, L θ x y * kernel k θ (b-1) x.1 ∂law k) - mu k θ b =
      -centered k θ b y.1 / b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Nat.succ_sub_one, single_projection_succ ht ht1, Nat.cast_succ]
  ring

def weighted (θ : ℝ) (m : ℕ) (x y : Mark k) : ℝ := L θ x y * kernel k θ m x.1

omit [NeZero k] in
theorem partial_meas (θ : ℝ) (m : ℕ) :
    Measurable (Function.uncurry (weighted (k:=k) θ m)) :=
  (measurable_L θ).mul ((kernel_continuous _ _ _).measurable.comp
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))

omit [NeZero k] in
theorem partial_bounds {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    (m : ℕ) (x y : Mark k) : 0 ≤ weighted θ m x y ∧ weighted θ m x y ≤ 1 := by
  have hu := L_bounds ht ht1 x y
  have hb := kernel_base (Nat.zero_lt_of_lt x.2.isLt) ht ht1 x.1.property.1 x.1.property.2
  exact ⟨mul_nonneg hu.1 (pow_nonneg hb.1 m),
    (mul_le_of_le_one_right hu.1 (pow_le_one₀ hb.1 hb.2)).trans hu.2⟩

theorem partial_product (θ : ℝ) (m : ℕ) (x z : Mark k) :
    (∫ y, weighted θ m x y * weighted θ m z y ∂law k) =
      W θ x z * V0 θ x z ^ m := by
  have h (y : Mark k) : weighted θ m x y * weighted θ m z y =
      L θ x y * L θ z y * (V0 θ x z ^ m) := by
    simp only [weighted, kernel, V0, mul_pow]
    ring
  simp_rw [h]
  rw [integral_mul_const]
  rfl

theorem bounded_int {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2)

theorem pair_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    (hb : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) :
    (∫ y, (∫ x, f x y ∂μ)^2 ∂ν) =
      ∫ z, ∫ y, f z.1 y * f z.2 y ∂ν ∂μ.prod μ := by
  have hi : Integrable
      (Function.uncurry (fun z : α × α ↦ fun y ↦ f z.1 y * f z.2 y)) ((μ.prod μ).prod ν) :=
    bounded_int
      ((hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      (fun z ↦
        have h := hb z.1.1 z.2
        have h' := hb z.1.2 z.2
        ⟨mul_nonneg h.1 h'.1, (mul_le_of_le_one_right h.1 h'.2).trans h.2⟩)
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ (fun y ↦ by
    dsimp; rw [sq, integral_prod_mul (fun x ↦ f x y) (fun x ↦ f x y)]))

theorem weighted_square {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (m : ℕ) :
    (∫ y, (∫ x, weighted θ m x y ∂law k)^2 ∂law k) =
      ∫ z, W θ z.1 z.2 * V0 θ z.1 z.2 ^ m ∂(law k).prod (law k) := by
  rw [pair_swap _ _ (partial_meas θ m) (partial_bounds ht ht1 m)]
  simp_rw [partial_product]

theorem weighted_expectation {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (m : ℕ) :
    (∫ y, ∫ x, weighted θ m x y ∂law k ∂law k) = mu k θ (m+1) := by
  have hi : Integrable (Function.uncurry (weighted θ m)) ((law k).prod (law k)) :=
    bounded_int (partial_meas θ m) (fun z ↦ partial_bounds ht ht1 m z.1 z.2)
  have he (x : Mark k) : (∫ y, weighted θ m x y ∂law k) = kernel k θ (m+1) x.1 := by
    unfold weighted kernel
    rw [integral_mul_const, L_integral, pow_succ, mul_comm]
  rw [← integral_integral_swap hi]
  simp_rw [he]
  rw [first_coordinate (kernel k θ (m+1)), kernel_mu (NeZero.pos k) ht]

theorem base_power {θ : ℝ} (ht : 0 < θ) (b : ℕ) :
    (∫ z, V0 θ z.1 z.2 ^ b ∂(law k).prod (law k)) = (mu k θ b)^2 := by
  have he (z : Mark k × Mark k) : V0 θ z.1 z.2 ^ b =
      kernel k θ b z.1.1 * kernel k θ b z.2.1 := mul_pow _ _ _
  simp_rw [he]
  rw [integral_prod_mul (fun x : Mark k ↦ kernel k θ b x.1) (fun x : Mark k ↦ kernel k θ b x.1),
    first_coordinate (kernel k θ b), kernel_mu (NeZero.pos k) ht, sq]


theorem W_meas (θ : ℝ) : Measurable (Function.uncurry (W (k:=k) θ)) := by
  change Measurable (fun z : Mark k × Mark k ↦ W θ z.1 z.2)
  simp only [pair_integral]
  have hi : Measurable (fun z : Mark k × Mark k ↦
      if z.1.2 = z.2.2 then min (z.1.1 : ℝ) z.2.1 / k else 0) :=
    Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const
  exact Measurable.add (by fun_prop) (measurable_const.mul hi)

omit [NeZero k] in
theorem V0_meas (θ : ℝ) : Measurable (Function.uncurry (V0 (k:=k) θ)) := by
  change Measurable (fun z : Mark k × Mark k ↦ V0 θ z.1 z.2)
  unfold V0
  fun_prop

theorem W_bounded {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (x z : Mark k) :
    0 ≤ W θ x z ∧ W θ x z ≤ 1 := by
  have h (y : Mark k) : 0 ≤ L θ x y * L θ z y ∧ L θ x y * L θ z y ≤ 1 :=
    have h1 := L_bounds ht ht1 x y
    have h2 := L_bounds ht ht1 z y
    ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_right h1.1 h2.2).trans h1.2⟩
  refine ⟨integral_nonneg (fun y ↦ (h y).1), ?_⟩
  simpa [W] using integral_mono_of_nonneg (μ := law k)
    (ae_of_all _ (fun y ↦ (h y).1)) (integrable_const (1:ℝ)) (ae_of_all _ (fun y ↦ (h y).2))

theorem V0_bounded {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (x z : Mark k) :
    0 ≤ V0 θ x z ∧ V0 θ x z ≤ 1 :=
  have h (y : Mark k) := kernel_base (NeZero.pos k) ht ht1 y.1.property.1 y.1.property.2
  ⟨mul_nonneg (h x).1 (h z).1, (mul_le_of_le_one_right (h x).1 (h z).2).trans (h x).2⟩

theorem centered_variance {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} {c : ℝ} (hf : Measurable f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (he : (∫ x, f x ∂ν) = c) :
    (∫ x, (f x - c)^2 ∂ν) = (∫ x, (f x)^2 ∂ν) - c^2 := by
  have hi : Integrable f ν := bounded_int hf hb
  have hj : Integrable (fun x ↦ f x ^ 2) ν := bounded_int (hf.pow_const _)
    (fun x ↦ ⟨sq_nonneg _, pow_le_one₀ (hb x).1 (hb x).2⟩)
  simp_rw [show ∀ x, (f x - c)^2 = f x ^ 2 - (2*c) * f x + c^2 from fun x ↦ by ring]
  rw [integral_add, integral_sub hj (hi.const_mul _), integral_const_mul, he,
    integral_const]
  · simp; ring
  · exact hj.sub (hi.const_mul _)
  · exact integrable_const _

theorem weighted_variance {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (m : ℕ) :
    (∫ y, ((∫ x, weighted θ m x y ∂law k) - mu k θ (m+1))^2 ∂law k) =
      (∫ z, W θ z.1 z.2 * V0 θ z.1 z.2 ^ m ∂(law k).prod (law k)) - mu k θ (m+1)^2 := by
  have h (y : Mark k) : 0 ≤ (∫ x, weighted θ m x y ∂law k) ∧
      (∫ x, weighted θ m x y ∂law k) ≤ 1 := by
    refine ⟨integral_nonneg (fun x ↦ (partial_bounds ht ht1 m x y).1), ?_⟩
    simpa using integral_mono_of_nonneg (μ := law k)
      (ae_of_all _ (fun x ↦ (partial_bounds ht ht1 m x y).1)) (integrable_const (1:ℝ))
      (ae_of_all _ (fun x ↦ (partial_bounds ht ht1 m x y).2))
  have hmeas := ((partial_meas (k:=k) θ m).stronglyMeasurable.integral_prod_left
    (μ := law k)).measurable
  rw [centered_variance hmeas h (weighted_expectation ht ht1 m), weighted_square ht ht1 m]

theorem W_int {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (b : ℕ) :
    Integrable (fun z ↦ W θ z.1 z.2 ^ b) ((law k).prod (law k)) :=
  bounded_int ((W_meas _).pow_const b) (fun z ↦
    have h := W_bounded ht ht1 z.1 z.2
    ⟨pow_nonneg h.1 b, pow_le_one₀ h.1 h.2⟩)

theorem V0_int {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (b : ℕ) :
    Integrable (fun z ↦ V0 θ z.1 z.2 ^ b) ((law k).prod (law k)) :=
  bounded_int ((V0_meas _).pow_const b) (fun z ↦
    have h := V0_bounded ht ht1 z.1 z.2
    ⟨pow_nonneg h.1 b, pow_le_one₀ h.1 h.2⟩)

theorem mixed_int {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (m : ℕ) :
    Integrable (fun z ↦ W θ z.1 z.2 * V0 θ z.1 z.2 ^ m) ((law k).prod (law k)) :=
  bounded_int ((W_meas _).mul ((V0_meas _).pow_const m)) (fun z ↦
    have h := W_bounded ht ht1 z.1 z.2
    have h' := V0_bounded ht ht1 z.1 z.2
    ⟨mul_nonneg h.1 (pow_nonneg h'.1 m),
      (mul_le_of_le_one_right h.1 (pow_le_one₀ h'.1 h'.2)).trans h.2⟩)

/-- The integral of D times the (b-1)-st power is the single-coordinate variance. -/
theorem linear_cancellation {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (m : ℕ) :
    (∫ y, ((∫ x, weighted θ m x y ∂law k) - mu k θ (m+1))^2 ∂law k) =
      ∫ z, D θ z.1 z.2 * V0 θ z.1 z.2 ^ m ∂(law k).prod (law k) := by
  have he (z : Mark k × Mark k) :
      D θ z.1 z.2 * V0 θ z.1 z.2 ^ m =
        W θ z.1 z.2 * V0 θ z.1 z.2 ^ m - V0 θ z.1 z.2 ^ (m+1) := by
    rw [W_formula, pow_succ]
    ring
  simp_rw [he]
  rw [weighted_variance ht ht1, integral_sub (mixed_int ht ht1 _) (V0_int ht ht1 _),
    base_power ht]

/-- The algebraic and integral step of (7), after computing the second moment of H. -/
theorem equation_seven {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) {b : ℕ} (hb : 0 < b) :
    (∫ z, W θ z.1 z.2 ^ b ∂(law k).prod (law k)) - mu k θ b ^ 2 -
      (b : ℝ) * (∫ y, ((∫ x, weighted θ (b-1) x y ∂law k) - mu k θ b)^2 ∂law k) =
    ∫ z, W θ z.1 z.2 ^ b - V0 θ z.1 z.2 ^ b -
      (b : ℝ) * D θ z.1 z.2 * V0 θ z.1 z.2 ^ (b-1) ∂(law k).prod (law k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have he (z : Mark k × Mark k) :
      D θ z.1 z.2 * V0 θ z.1 z.2 ^ m =
        W θ z.1 z.2 * V0 θ z.1 z.2 ^ m - V0 θ z.1 z.2 ^ (m+1) := by
    rw [W_formula, pow_succ]
    ring
  have hi : Integrable (fun z ↦ D θ z.1 z.2 * V0 θ z.1 z.2 ^ m) ((law k).prod (law k)) := by
    simp_rw [he]
    exact (mixed_int ht ht1 m).sub (V0_int ht ht1 _)
  simp only [Nat.succ_sub_one, mul_assoc (↑(m+1 : ℕ) : ℝ)]
  rw [linear_cancellation ht ht1, integral_sub, integral_sub (W_int ht ht1 _)
    (V0_int ht ht1 _), integral_const_mul, base_power ht]
  · exact (W_int ht ht1 _).sub (V0_int ht ht1 _)
  · exact hi.const_mul _

end Peaks281.Proj

-- Type and axiom checks
#check @Peaks281.Proj.Mark
#print axioms Peaks281.Proj.Mark
#check @Peaks281.Proj.colors
#print axioms Peaks281.Proj.colors
#check @Peaks281.Proj.law
#print axioms Peaks281.Proj.law
#check @Peaks281.Proj.colorsProb
#print axioms Peaks281.Proj.colorsProb
#check @Peaks281.Proj.lawProb
#print axioms Peaks281.Proj.lawProb
#check @Peaks281.Proj.col_mass
#print axioms Peaks281.Proj.col_mass
#check @Peaks281.Proj.before
#print axioms Peaks281.Proj.before
#check @Peaks281.Proj.after
#print axioms Peaks281.Proj.after
#check @Peaks281.Proj.L
#print axioms Peaks281.Proj.L
#check @Peaks281.Proj.before_meas
#print axioms Peaks281.Proj.before_meas
#check @Peaks281.Proj.after_meas
#print axioms Peaks281.Proj.after_meas
#check @Peaks281.Proj.L_eq
#print axioms Peaks281.Proj.L_eq
#check @Peaks281.Proj.before_mass
#print axioms Peaks281.Proj.before_mass
#check @Peaks281.Proj.pair_mass
#print axioms Peaks281.Proj.pair_mass
#check @Peaks281.Proj.unit_integral
#print axioms Peaks281.Proj.unit_integral
#check @Peaks281.Proj.unit_tail
#print axioms Peaks281.Proj.unit_tail
#check @Peaks281.Proj.measurable_L
#print axioms Peaks281.Proj.measurable_L
#check @Peaks281.Proj.L_bounds
#print axioms Peaks281.Proj.L_bounds
#check @Peaks281.Proj.W
#print axioms Peaks281.Proj.W
#check @Peaks281.Proj.L_integral
#print axioms Peaks281.Proj.L_integral
#check @Peaks281.Proj.pair_integral
#print axioms Peaks281.Proj.pair_integral
#check @Peaks281.Proj.V0
#print axioms Peaks281.Proj.V0
#check @Peaks281.Proj.D
#print axioms Peaks281.Proj.D
#check @Peaks281.Proj.W_formula
#print axioms Peaks281.Proj.W_formula
#check @Peaks281.Proj.first_coordinate
#print axioms Peaks281.Proj.first_coordinate
#check @Peaks281.Proj.tail_coordinate
#print axioms Peaks281.Proj.tail_coordinate
#check @Peaks281.Proj.kernel_int
#print axioms Peaks281.Proj.kernel_int
#check @Peaks281.Proj.single_raw
#print axioms Peaks281.Proj.single_raw
#check @Peaks281.Proj.single_projection_succ
#print axioms Peaks281.Proj.single_projection_succ
#check @Peaks281.Proj.single_projection
#print axioms Peaks281.Proj.single_projection
#check @Peaks281.Proj.weighted
#print axioms Peaks281.Proj.weighted
#check @Peaks281.Proj.partial_meas
#print axioms Peaks281.Proj.partial_meas
#check @Peaks281.Proj.partial_bounds
#print axioms Peaks281.Proj.partial_bounds
#check @Peaks281.Proj.partial_product
#print axioms Peaks281.Proj.partial_product
#check @Peaks281.Proj.bounded_int
#print axioms Peaks281.Proj.bounded_int
#check @Peaks281.Proj.pair_swap
#print axioms Peaks281.Proj.pair_swap
#check @Peaks281.Proj.weighted_square
#print axioms Peaks281.Proj.weighted_square
#check @Peaks281.Proj.weighted_expectation
#print axioms Peaks281.Proj.weighted_expectation
#check @Peaks281.Proj.base_power
#print axioms Peaks281.Proj.base_power
#check @Peaks281.Proj.W_meas
#print axioms Peaks281.Proj.W_meas
#check @Peaks281.Proj.V0_meas
#print axioms Peaks281.Proj.V0_meas
#check @Peaks281.Proj.W_bounded
#print axioms Peaks281.Proj.W_bounded
#check @Peaks281.Proj.V0_bounded
#print axioms Peaks281.Proj.V0_bounded
#check @Peaks281.Proj.centered_variance
#print axioms Peaks281.Proj.centered_variance
#check @Peaks281.Proj.weighted_variance
#print axioms Peaks281.Proj.weighted_variance
#check @Peaks281.Proj.W_int
#print axioms Peaks281.Proj.W_int
#check @Peaks281.Proj.V0_int
#print axioms Peaks281.Proj.V0_int
#check @Peaks281.Proj.mixed_int
#print axioms Peaks281.Proj.mixed_int
#check @Peaks281.Proj.linear_cancellation
#print axioms Peaks281.Proj.linear_cancellation
#check @Peaks281.Proj.equation_seven
#print axioms Peaks281.Proj.equation_seven
