import Input
import Edge
import Projection
import Moments

/-! Fixed-shore marked iid inputs, time projections, and the conditional mean. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped unitInterval Classical
noncomputable section
namespace Peaks281.MarkBridge

variable {a b k : ℕ}

abbrev Pair (a b k : ℕ) := (Fin a → Proj.Mark k) × (Fin b → Proj.Mark k)

def pairLaw (a b k : ℕ) [NeZero k] : Measure (Pair a b k) :=
  (Moments.row (Proj.law k) a).prod (Moments.row (Proj.law k) b)

instance [NeZero k] : IsProbabilityMeasure (pairLaw a b k) := by
  unfold pairLaw Moments.row
  infer_instance

def joinMarks (ω : Pair a b k) : Vertex a b → Proj.Mark k :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Vertex a b ↦ Proj.Mark k)).symm ω

def times (ω : Pair a b k) : Rank.Times a b := fun v ↦ (joinMarks ω v).1
def colors (ω : Pair a b k) : Colors a b k := fun v ↦ (joinMarks ω v).2
def labels (ω : Pair a b k) : Label a b := Rank.label (times ω)

def inputs (ω : Pair a b k) := (labels ω, colors ω)

variable [NeZero k]

theorem colors_uniform : Proj.colors k = uniformOn univ := by
  refine Measure.ext_of_singleton fun c ↦ ?_
  rw [Proj.colors, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, uniformOn_univ, Measure.count_singleton, one_div]

theorem join_preserves :
    MeasurePreserving joinMarks (pairLaw a b k)
      (Measure.pi fun _ : Vertex a b ↦ Proj.law k) :=
  measurePreserving_sumPiEquivProdPi_symm (X := fun _ ↦ Proj.Mark k) (fun _ ↦ Proj.law k)

theorem times_colors :
    MeasurePreserving (fun ω : Pair a b k ↦ (times ω, colors ω)) (pairLaw a b k)
      ((Rank.timesLaw a b).prod
        (Measure.pi fun _ : Vertex a b ↦ (uniformOn univ : Measure (Fin k)))) := by
  have split := measurePreserving_arrowProdEquivProdArrow I (Fin k) (Vertex a b)
    (fun _ ↦ volume) (fun _ ↦ Proj.colors k)
  have clock : MeasurePreserving (fun t : Vertex a b → I ↦ fun i ↦ (t i : ℝ))
      (Measure.pi fun _ ↦ volume) (Rank.timesLaw a b) :=
    measurePreserving_pi (fun _ ↦ volume) (fun _ ↦ Rank.clock)
      (f := fun _ ↦ ((↑) : I → ℝ)) (fun _ ↦ unitInterval.measurePreserving_coe)
  rw [← colors_uniform]
  exact (clock.prod (MeasurePreserving.id _)).comp (split.comp join_preserves)

theorem times_preserving : MeasurePreserving times (pairLaw a b k) (Rank.timesLaw a b) :=
  measurePreserving_fst.comp times_colors

theorem inputs_preserving (r : Row) :
    MeasurePreserving inputs (pairLaw r.a r.b k)
      ((Edge.labelsLaw r).prod (Edge.colorsLaw k r)) :=
  (Rank.uniform_label.prod (MeasurePreserving.id (Edge.colorsLaw k r))).comp times_colors

theorem order_ae :
    ∀ᵐ ω ∂pairLaw a b k, ∀ i j, labels ω i < labels ω j ↔ times ω j < times ω i :=
  times_preserving.quasiMeasurePreserving.ae Rank.ae_order

section Deterministic
omit [NeZero k]

theorem times_left (ω : Pair a b k) (i : Fin a) : times ω (.inl i) = (ω.1 i).1 := rfl
theorem times_right (ω : Pair a b k) (j : Fin b) : times ω (.inr j) = (ω.2 j).1 := rfl
theorem colors_left (ω : Pair a b k) (i : Fin a) : colors ω (.inl i) = (ω.1 i).2 := rfl
theorem colors_right (ω : Pair a b k) (j : Fin b) : colors ω (.inr j) = (ω.2 j).2 := rfl

def earlier (x : Proj.Mark k) (y : Fin b → Proj.Mark k) :=
  Finset.univ.filter fun j ↦ (y j).1 < x.1 ∧ (y j).2 = x.2

theorem F_power (θ : ℝ) (x : Proj.Mark k) (y : Fin b → Proj.Mark k) :
    Moments.F (Proj.L θ) b x y = (1 - θ) ^ (earlier x y).card := by
  unfold Moments.F earlier
  rw [← Finset.prod_const, Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ ↦ Proj.L_eq θ x (y j)

theorem block_left (ω : Pair a b k)
    (ho : ∀ v w, labels ω v < labels ω w ↔ times ω w < times ω v) (i : Fin a) :
    (earlier (ω.1 i) ω.2).card = (Edge.block (labels ω) (colors ω) (.inl i)).card := by
  refine Finset.card_bij (fun j _ ↦ (i, j)) ?_ ?_ ?_
  · intro j hj
    obtain ⟨ht, hc⟩ := (Finset.mem_filter.mp hj).2
    exact (Edge.mem_block _ _ _ _).mpr (.inl ⟨rfl, hc.symm, (ho _ _).mpr ht⟩)
  · exact fun j _ j' _ h ↦ congrArg Prod.snd h
  · rintro ⟨i', j⟩ hd
    rcases (Edge.mem_block _ _ _ _).mp hd with ⟨he, hc, ht⟩ | ⟨he, _⟩
    · have hi : i = i' := Sum.inl.inj he
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ho _ _).mp ht, hc.symm⟩,
        Prod.ext hi rfl⟩
    · cases he

theorem block_right (ω : Pair a b k)
    (ho : ∀ v w, labels ω v < labels ω w ↔ times ω w < times ω v) (j : Fin b) :
    (earlier (ω.2 j) ω.1).card = (Edge.block (labels ω) (colors ω) (.inr j)).card := by
  refine Finset.card_bij (fun i _ ↦ (i, j)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨ht, hc⟩ := (Finset.mem_filter.mp hi).2
    exact (Edge.mem_block _ _ _ _).mpr (.inr ⟨rfl, hc.symm, (ho _ _).mpr ht⟩)
  · exact fun i _ i' _ h ↦ congrArg Prod.fst h
  · rintro ⟨i, j'⟩ hd
    rcases (Edge.mem_block _ _ _ _).mp hd with ⟨he, _⟩ | ⟨he, hc, ht⟩
    · cases he
    · have hj : j = j' := Sum.inr.inj he
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ho _ _).mp ht, hc.symm⟩,
        Prod.ext rfl hj⟩

def shore (θ : ℝ) (x : Fin a → Proj.Mark k) (y : Fin b → Proj.Mark k) :=
  ∑ i, Moments.F (Proj.L θ) b (x i) y

def total (θ : ℝ) (ω : Pair a b k) := shore θ ω.1 ω.2 + shore θ ω.2 ω.1

theorem total_eq (θ : ℝ) (ω : Pair a b k)
    (ho : ∀ v w, labels ω v < labels ω w ↔ times ω w < times ω v) :
    total θ ω = ∑ v, (1 - θ) ^ (Edge.block (labels ω) (colors ω) v).card := by
  rw [Fintype.sum_sum_type]
  unfold total shore
  simp_rw [F_power, block_left ω ho, block_right ω ho]

end Deterministic

theorem ae_M (r : Row) :
    (fun ω ↦ Edge.M r (labels ω) (colors ω)) =ᵐ[pairLaw r.a r.b k] total r.p :=
  order_ae.mono fun ω ho ↦ (total_eq r.p ω ho).symm

theorem ae_Q (r : Row) :
    (fun ω ↦ Edge.Q r (labels ω) (colors ω)) =ᵐ[pairLaw r.a r.b k]
      fun ω ↦ total r.p ω - total (Asym.star r.p) ω := by
  filter_upwards [order_ae (a := r.a) (b := r.b) (k := k)] with ω ho
  rw [Edge.Q_eq, total_eq r.p ω ho, total_eq (Asym.star r.p) ω ho]
  rfl

/-- The first-order sum from one shore, with the terms on the opposite shore subtracted. -/
def shoreProj (θ : ℝ) (x : Fin a → Proj.Mark k) (y : Fin b → Proj.Mark k) :=
  (∑ i, Asym.centered k θ b (x i).1) -
  ((a : ℝ) / b) * ∑ j, Asym.centered k θ b (y j).1

def bothProj (θ : ℝ) (ω : Pair a b k) := shoreProj θ ω.1 ω.2 + shoreProj θ ω.2 ω.1

omit [NeZero k] in
theorem proj_eq (θ : ℝ) (ha : 0 < a) (hb : 0 < b) (ω : Pair a b k) :
    Input.proj k a b θ (times ω) = bothProj θ ω := by
  have hi : ((a : ℝ) / b)⁻¹ = (b : ℝ) / a := inv_div _ _
  have right (x : ℝ) : -((a : ℝ) / b) * Input.wave k a b θ x =
      Asym.centered k θ a x - ((a : ℝ) / b) * Asym.centered k θ b x := by
    unfold Input.wave
    rw [hi]
    field_simp
    ring
  rw [Input.proj, Fintype.sum_sum_type]
  simp only [Input.Z, Input.term, Input.weight, times_left, times_right, one_mul, right]
  unfold bothProj shoreProj Input.wave
  rw [hi, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem proj_map (θ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (pairLaw a b k).map (bothProj θ) = (Rank.timesLaw a b).map (Input.proj k a b θ) := by
  have h : Measurable (Input.proj k a b θ) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ Input.measurable_Z k θ i)
  have he : bothProj θ = Input.proj k a b θ ∘ (times : Pair a b k → Rank.Times a b) :=
    funext fun ω ↦ (proj_eq θ ha hb ω).symm
  rw [he, ← Measure.map_map h times_preserving.measurable, times_preserving.map_eq]

theorem proj_variance {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (ha : 0 < a) (hb : 0 < b) :
    variance (bothProj θ) (pairLaw a b k) = Asym.projection k a b θ := by
  have h : Measurable (Input.proj k a b θ) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ Input.measurable_Z k θ i)
  have he : bothProj θ = fun ω : Pair a b k ↦ Input.proj k a b θ (times ω) :=
    funext fun ω ↦ (proj_eq θ ha hb ω).symm
  rw [he, times_preserving.variance_fun_comp h.aemeasurable,
    Input.proj_variance (NeZero.pos k) ht ht1 _ _ hb]

/-- Any finite-model test of the two conditional moments transfers, jointly. -/
theorem integral_MQ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : Row) (f : ℝ → ℝ → E) :
    (∫ l, ∫ c, f (Edge.M r l c) (Edge.Q r l c) ∂Edge.colorsLaw k r ∂Edge.labelsLaw r) =
      ∫ ω, f (total r.p ω) (total r.p ω - total (Asym.star r.p) ω) ∂pairLaw r.a r.b k := by
  let g := fun s : Label r.a r.b × Colors r.a r.b k ↦ f (Edge.M r s.1 s.2) (Edge.Q r s.1 s.2)
  have hm := inputs_preserving (k := k) r
  refine (integral_prod g (μ := Edge.labelsLaw r) (ν := Edge.colorsLaw k r)
    Integrable.of_finite).symm.trans ?_
  have hg : Integrable g ((pairLaw r.a r.b k).map inputs) := Integrable.of_finite
  rw [← hm.map_eq, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_M (k := k) r, ae_Q (k := k) r] with ω hM hQ
  exact congrArg₂ f hM hQ

theorem mean_eq (r : Row) :
    Peaks281.mean k r = ∫ ω, total r.p ω ∂pairLaw r.a r.b k :=
  (Edge.mean_law (k := k) r).trans (integral_MQ r (fun m _ ↦ m))

theorem variance_eq (r : Row) :
    varS k r = ∫ ω, total r.p ω - total (Asym.star r.p) ω +
      (total r.p ω - Peaks281.mean k r) ^ 2 ∂pairLaw r.a r.b k :=
  (Edge.variance_law (k := k) r).trans
    (integral_MQ r (fun m q ↦ q + (m - Peaks281.mean k r) ^ 2))


/-- Individual terms on the same probability space as the conditional edge moments. -/
def X (θ : ℝ) (i : Vertex a b) (ω : Pair a b k) := Input.Z k θ i (times ω)

theorem X_measurable (θ : ℝ) (i : Vertex a b) : Measurable (X (k := k) θ i) :=
  (Input.measurable_Z k θ i).comp times_preserving.measurable

theorem X_independent (θ : ℝ) : iIndepFun (X θ) (pairLaw a b k) := by
  have hi : iIndepFun (fun i (ω : Pair a b k) ↦ times ω i) (pairLaw a b k) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦
      ((measurable_pi_apply i).comp times_preserving.measurable).aemeasurable).mpr ?_
    change (pairLaw a b k).map times = _
    rw [times_preserving.map_eq]
    exact congrArg Measure.pi (funext fun i ↦
      ((measurePreserving_eval (fun _ : Vertex a b ↦ Rank.clock) i).comp times_preserving).map_eq.symm)
  exact hi.comp (Input.term k θ) (fun i ↦ (Input.continuous_term k θ i).measurable)

theorem X_bound {θ : ℝ} (hp : 0 < θ) (hu : θ < 1) (i : Vertex a b) :
    ∀ᵐ ω ∂pairLaw a b k, |X θ i ω| ≤ Input.cap a b :=
  times_preserving.quasiMeasurePreserving.ae (Input.bound_Z (NeZero.pos k) hp hu i)

theorem X_mean {θ : ℝ} (hp : 0 < θ) (i : Vertex a b) :
    (∫ ω, X θ i ω ∂pairLaw a b k) = 0 := by
  have h := times_preserving (a := a) (b := b) (k := k)
  have e := integral_map h.aemeasurable (Input.measurable_Z k θ i).aestronglyMeasurable
  rw [h.map_eq, Input.mean_Z (NeZero.pos k) hp] at e
  exact e.symm

theorem X_var_sum {θ : ℝ} (hp : 0 < θ) (hb : 0 < b) :
    (∑ i : Vertex a b, variance (X θ i) (pairLaw a b k)) = Asym.projection k a b θ := by
  refine Eq.trans ?_ (Input.sum_var_Z (NeZero.pos k) hp a b hb)
  exact Finset.sum_congr rfl fun i _ ↦
    times_preserving.variance_fun_comp (Input.measurable_Z k θ i).aemeasurable

omit [NeZero k] in
theorem X_sum (θ : ℝ) (ha : 0 < a) (hb : 0 < b) (ω : Pair a b k) :
    (∑ i, X θ i ω) = bothProj θ ω :=
  proj_eq θ ha hb ω

/-- The square of the actual projection residual is integrable. -/
theorem residual_integrable (r : Row) :
    Integrable (fun ω ↦ (Edge.M r (labels ω) (colors ω) - Peaks281.mean k r -
      ∑ i, X r.p i ω)^2) (pairLaw r.a r.b k) := by
  let f := fun s : Label r.a r.b × Colors r.a r.b k ↦ Edge.M r s.1 s.2 - Peaks281.mean k r
  have hf : MemLp f 2 ((Edge.labelsLaw r).prod (Edge.colorsLaw k r)) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable f).aestronglyMeasurable).mpr
      Integrable.of_finite
  have hx : MemLp (fun ω ↦ ∑ i, X r.p i ω) 2 (pairLaw r.a r.b k) :=
    memLp_finsetSum Finset.univ fun i _ ↦
      (Input.memLp_Z (NeZero.pos k) r.hp r.hlt i).comp_measurePreserving times_preserving
  exact ((hf.comp_measurePreserving (inputs_preserving r)).sub hx).integrable_sq

theorem residual_eq (r : Row) :
    (∫ ω, (Edge.M r (labels ω) (colors ω) - Peaks281.mean k r -
      ∑ i, X r.p i ω)^2 ∂pairLaw r.a r.b k) =
    ∫ ω, (total r.p ω - Peaks281.mean k r - bothProj r.p ω)^2 ∂pairLaw r.a r.b k := by
  refine integral_congr_ae ?_
  filter_upwards [ae_M (k := k) r] with ω hM
  rw [hM, X_sum r.p r.ha r.hb]

#eval Lean.versionString
#print axioms Pair
#print axioms pairLaw
#print axioms joinMarks
#print axioms times
#print axioms colors
#print axioms labels
#print axioms inputs
#print axioms colors_uniform
#print axioms join_preserves
#print axioms times_colors
#print axioms times_preserving
#print axioms inputs_preserving
#print axioms order_ae
#print axioms times_left
#print axioms times_right
#print axioms colors_left
#print axioms colors_right
#print axioms earlier
#print axioms F_power
#print axioms block_left
#print axioms block_right
#print axioms shore
#print axioms total
#print axioms total_eq
#print axioms ae_M
#print axioms ae_Q
#print axioms shoreProj
#print axioms bothProj
#print axioms proj_eq
#print axioms proj_map
#print axioms proj_variance
#print axioms integral_MQ
#print axioms mean_eq
#print axioms variance_eq
#print axioms X
#print axioms X_measurable
#print axioms X_independent
#print axioms X_bound
#print axioms X_mean
#print axioms X_var_sum
#print axioms X_sum
#print axioms residual_integrable
#print axioms residual_eq
end Peaks281.MarkBridge
