import Model
import Mathlib.Data.Finset.Sort

/-! Uniform descending labels from iid clocks, for the fixed-shore sample space. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Peaks281.Rank

/-- Lebesgue probability on the closed unit interval, regarded as a measure on the reals. -/
def clock : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure clock := ⟨by
  simp [clock, Real.volume_Icc]⟩

instance : NullSingletonClass clock := by unfold clock; infer_instance

/-- Independence and nonatomicity exclude ties altogether on any finite index set. -/
theorem ae_injective {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : ∀ᵐ t ∂(Measure.pi fun _ : ι ↦ μ), Function.Injective t := by
  have hi : iIndepFun (fun (i : ι) (t : ι → ℝ) ↦ t i) (Measure.pi fun _ : ι ↦ μ) :=
    iIndepFun_pi (μ := fun _ : ι ↦ μ) (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have hd : (μ.prod μ) (diagonal ℝ) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have hs (x : ℝ) : Prod.mk x ⁻¹' diagonal ℝ = {x} := by
      ext y
      exact eq_comm
    simp_rw [hs, measure_singleton]
    simp
  change ∀ᵐ t ∂(Measure.pi fun _ : ι ↦ μ), ∀ i j, t i = t j → i = j
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ ↦ hij
  have hmap : (Measure.pi fun _ : ι ↦ μ).map (fun t ↦ (t i, t j)) = μ.prod μ := by
    rw [IndepFun.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable (hi.indepFun hij)]
    exact congrArg₂ Measure.prod (measurePreserving_eval (fun _ ↦ μ) i).map_eq
      (measurePreserving_eval (fun _ ↦ μ) j).map_eq
  rw [ae_iff]
  simp [hij]
  rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_diagonal] at hd
  exact hd

variable {a b : ℕ}

abbrev Times (a b : ℕ) := Vertex a b → ℝ

/-- Smaller time means strictly larger label. -/
def cell (l : Label a b) : Set (Times a b) := {t | ∀ i j, l i < l j → t j < t i}

theorem cell_measurable (l : Label a b) : MeasurableSet (cell l) := by
  simp only [cell, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

theorem cell_order {l : Label a b} {t : Times a b} (h : t ∈ cell l) (i j : Vertex a b) :
    l i < l j ↔ t j < t i := by
  refine ⟨h i j, fun ht ↦ ?_⟩
  rcases lt_trichotomy (l i) (l j) with hlt | he | hgt
  · exact hlt
  · exact False.elim (ht.ne (congrArg t (l.injective he).symm))
  · exact False.elim ((h j i hgt).not_ge ht.le)

theorem cell_injective {l : Label a b} {t : Times a b} (h : t ∈ cell l) :
    Function.Injective t := by
  intro i j he
  exact l.injective (le_antisymm
    (le_of_not_gt fun hh ↦ (h j i hh).ne he)
    (le_of_not_gt fun hh ↦ (h i j hh).ne he.symm))

theorem descending_exists {ι : Type*} [Fintype ι] {n : ℕ} (hn : Fintype.card ι = n)
    {t : ι → ℝ} (ht : Function.Injective t) :
    ∃ l : ι ≃ Fin n, ∀ i j, l i < l j → t j < t i := by
  let : LinearOrder ι := LinearOrder.lift' (fun i ↦ -t i)
    (fun _ _ h ↦ ht (neg_injective h))
  let e := (Fintype.orderIsoFinOfCardEq ι hn).symm
  refine ⟨e.toEquiv, fun i j h ↦ ?_⟩
  have h' : i < j := e.lt_iff_lt.mp h
  exact neg_lt_neg_iff.mp (show -t i < -t j from h')

theorem cell_exists {t : Times a b} (ht : Function.Injective t) :
    ∃ l : Label a b, t ∈ cell l :=
  descending_exists (by simp [Vertex]) ht

theorem cell_unique {t : Times a b} {l m : Label a b} (hl : t ∈ cell l)
    (hm : t ∈ cell m) : l = m := by
  let e : Fin (a + b) ≃o Fin (a + b) :=
    { l.symm.trans m with
      map_rel_iff' := by
        intro i j
        change m (l.symm i) ≤ m (l.symm j) ↔ i ≤ j
        rw [← not_lt, ← not_lt, cell_order hm, ← cell_order hl,
          l.apply_symm_apply, l.apply_symm_apply] }
  have he := Subsingleton.elim e (OrderIso.refl _)
  apply Equiv.ext
  intro i
  have h := DFunLike.congr_fun he (l i)
  change m (l.symm (l i)) = l i at h
  simpa using h.symm

open Classical in
/-- Ranks are total functions. Tied clocks use the fixed disjoint-sum labeling. -/
def label (t : Times a b) : Label a b :=
  if h : Function.Injective t then (cell_exists h).choose else finSumFinEquiv

theorem label_spec {t : Times a b} (ht : Function.Injective t) : t ∈ cell (label t) := by
  rw [label, dif_pos ht]
  exact (cell_exists ht).choose_spec

theorem label_eq_iff {t : Times a b} (ht : Function.Injective t) (l : Label a b) :
    label t = l ↔ t ∈ cell l :=
  ⟨fun h ↦ h ▸ label_spec ht, fun h ↦ cell_unique (label_spec ht) h⟩

theorem measurable_label : Measurable (label : Times a b → Label a b) := by
  have hgood : MeasurableSet {t : Times a b | Function.Injective t} := by
    have he : {t : Times a b | Function.Injective t} = ⋃ l, cell l := by
      ext t
      rw [mem_iUnion]
      exact ⟨cell_exists, fun ⟨_, h⟩ ↦ cell_injective h⟩
    rw [he]
    exact MeasurableSet.iUnion cell_measurable
  have he (l : Label a b) : label ⁻¹' {l} =
      cell l ∪ ({t | Function.Injective t}ᶜ ∩ { _t : Times a b | (finSumFinEquiv : Label a b) = l}) := by
    ext t
    by_cases ht : Function.Injective t
    · simp [ht, label_eq_iff ht]
    · have hc : t ∉ cell l := fun h ↦ ht (cell_injective h)
      simp [label, ht, hc]
  refine measurable_to_countable fun y ↦ ?_
  rw [he]
  exact (cell_measurable _).union (hgood.compl.inter (MeasurableSet.const _))

def timesLaw (a b : ℕ) : Measure (Times a b) := Measure.pi fun _ ↦ clock
instance : IsProbabilityMeasure (timesLaw a b) := by unfold timesLaw; infer_instance

theorem ae_order :
    ∀ᵐ t ∂timesLaw a b, ∀ i j, label t i < label t j ↔ t j < t i :=
  (ae_injective (ι := Vertex a b) clock).mono fun _ h ↦ cell_order (label_spec h)

/-- Every permutation of the original vertices preserves product time measure. -/
theorem reindex (e : Equiv.Perm (Vertex a b)) :
    MeasurePreserving (fun t : Times a b ↦ t ∘ e) (timesLaw a b) (timesLaw a b) := by
  exact measurePreserving_arrowCongr' (fun _ ↦ clock) (fun _ ↦ clock)
    e.symm (MeasurableEquiv.refl ℝ) (fun _ ↦ MeasurePreserving.id clock)

/-- All strict-order cells have exactly the same mass. -/
theorem cell_mass (l m : Label a b) : timesLaw a b (cell l) = timesLaw a b (cell m) := by
  let e := m.trans l.symm
  have he : (fun t : Times a b ↦ t ∘ e) ⁻¹' cell m = cell l := by
    ext t
    change (∀ i j, m i < m j → t (e j) < t (e i)) ↔ ∀ i j, l i < l j → t j < t i
    constructor
    · intro h i j hij
      simpa [e] using h (m.symm (l i)) (m.symm (l j)) (by simpa using hij)
    · intro h i j hij
      exact h _ _ (by simpa [e] using hij)
  rw [← he]
  exact (reindex e).measure_preimage (cell_measurable m).nullMeasurableSet

theorem label_mass (l : Label a b) :
    ((timesLaw a b).map label) {l} = timesLaw a b (cell l) := by
  rw [Measure.map_apply measurable_label (measurableSet_singleton _)]
  exact measure_congr ((ae_injective (ι := Vertex a b) clock).mono
    fun _ h ↦ propext (label_eq_iff h l))

/-- The pushforward is precisely the first factor of the finite model. -/
theorem uniform_label : MeasurePreserving (label : Times a b → Label a b)
    (timesLaw a b) (uniformOn univ) := by
  refine ⟨measurable_label, Measure.ext_of_singleton fun l ↦ ?_⟩
  have hc : (Fintype.card (Label a b) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [uniformOn_univ, Measure.count_singleton, ENNReal.eq_div_iff hc (by finiteness)]
  have hm (m : Label a b) :
      (timesLaw a b).map label {m} = (timesLaw a b).map label {l} := by
    rw [label_mass, label_mass, cell_mass m l]
  calc
    _ = ∑ _m : Label a b, (timesLaw a b).map label {l} := by simp
    _ = ∑ m : Label a b, (timesLaw a b).map label {m} :=
      Finset.sum_congr rfl fun m _ ↦ (hm m).symm
    _ = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, Measure.map_apply measurable_label
        MeasurableSet.univ, preimage_univ, measure_univ]

abbrev ClockSample (a b k : ℕ) := Times a b × Colors a b k × Edges a b

def generate {k : ℕ} : ClockSample a b k → Sample a b k := Prod.map label id

def clockLaw (k : ℕ) (r : Row) : Measure (ClockSample r.a r.b k) :=
  (timesLaw r.a r.b).prod ((Measure.pi fun _ ↦ uniformOn univ).prod (Measure.pi fun _ ↦ r.coin))

/-- No condition on the clocks is needed in the pushforward to the full sample model. -/
theorem generate_preserving (r : Row) (k : ℕ) [NeZero k] :
    MeasurePreserving generate (clockLaw k r) (law k r) := by
  unfold generate clockLaw law
  exact uniform_label.prod (MeasurePreserving.id _)

variable {k : ℕ}

/-- The peak test using only the clocks, colors and graph. -/
def clockPeak (ω : ClockSample a b k) (v : Vertex a b) : Prop :=
  ∀ w, joined ω.2.2 v w → ω.2.1 v = ω.2.1 w → ¬ω.1 w < ω.1 v

open Classical in
def clockCount (ω : ClockSample a b k) : ℝ :=
  ∑ v, if clockPeak ω v then (1 : ℝ) else 0

theorem ae_peaks (r : Row) (k : ℕ) [NeZero k] :
    ∀ᵐ ω ∂clockLaw k r, ∀ v, clockPeak ω v ↔ peak (generate ω) v := by
  unfold clockLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_order (a := r.a) (b := r.b))] with ω h
  intro v
  change (∀ w, joined ω.2.2 v w → ω.2.1 v = ω.2.1 w → ¬ω.1 w < ω.1 v) ↔
    ∀ w, joined ω.2.2 v w → ω.2.1 v = ω.2.1 w → label ω.1 w ≤ label ω.1 v
  simp only [← not_lt, h]

theorem ae_count (r : Row) (k : ℕ) [NeZero k] :
    clockCount =ᵐ[clockLaw k r] Peaks281.count ∘ generate := by
  filter_upwards [ae_peaks r k] with ω h
  simp only [clockCount, Function.comp_apply, Peaks281.count]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : clockPeak ω v
  · rw [if_pos hv, if_pos ((h v).mp hv)]
  · rw [if_neg hv, if_neg (mt (h v).mpr hv)]

/-- Equality of the actual finite-sample distributions under the two constructions. -/
theorem count_law (r : Row) (k : ℕ) [NeZero k] :
    (clockLaw k r).map clockCount = (law k r).map Peaks281.count := by
  have hf : Measurable (Peaks281.count : Sample r.a r.b k → ℝ) :=
    measurable_of_countable _
  rw [Measure.map_congr (ae_count r k), ← Measure.map_map hf (generate_preserving r k).measurable,
    (generate_preserving r k).map_eq]

theorem clockCount_aemeasurable (r : Row) (k : ℕ) [NeZero k] :
    AEMeasurable clockCount (clockLaw k r) :=
  ((measurable_of_countable Peaks281.count).comp
    (generate_preserving r k).measurable).aemeasurable.congr (ae_count r k).symm

theorem clock_mean (r : Row) (k : ℕ) [NeZero k] :
    (∫ ω, clockCount ω ∂clockLaw k r) = mean k r := by
  unfold mean
  rw [integral_congr_ae (ae_count r k)]
  have hf : Measurable (Peaks281.count : Sample r.a r.b k → ℝ) :=
    measurable_of_countable _
  rw [← (generate_preserving r k).map_eq, integral_map (generate_preserving r k).aemeasurable
    hf.aestronglyMeasurable]
  rfl

theorem clock_var (r : Row) (k : ℕ) [NeZero k] :
    variance clockCount (clockLaw k r) = varS k r := by
  rw [variance_congr (ae_count r k)]
  exact (generate_preserving r k).variance_fun_comp
    (measurable_of_countable Peaks281.count).aemeasurable

#eval Lean.versionString
#print axioms clock
#print axioms ae_injective
#print axioms Times
#print axioms cell
#print axioms cell_measurable
#print axioms cell_order
#print axioms cell_injective
#print axioms descending_exists
#print axioms cell_exists
#print axioms cell_unique
#print axioms label
#print axioms label_spec
#print axioms label_eq_iff
#print axioms measurable_label
#print axioms timesLaw
#print axioms ae_order
#print axioms reindex
#print axioms cell_mass
#print axioms label_mass
#print axioms uniform_label
#print axioms ClockSample
#print axioms generate
#print axioms clockLaw
#print axioms generate_preserving
#print axioms clockPeak
#print axioms clockCount
#print axioms ae_peaks
#print axioms ae_count
#print axioms count_law
#print axioms clockCount_aemeasurable
#print axioms clock_mean
#print axioms clock_var
end Peaks281.Rank
