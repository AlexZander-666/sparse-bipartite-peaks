import Join

/-! Finite input-layer variance, the two bounds for the true count, and concentration
of the conditional edge variance on the actual labeling and color space. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace Peaks281.MarkBridge

/-- The three finite projection facts used on each row, with no limiting assumptions. -/
structure Facts (k : ℕ) [NeZero k] (r : Row) : Prop where
  avg : (∫ ω, total r.p ω ∂pairLaw r.a r.b k) = Asym.mean k r.a r.b r.p
  orth : (∫ ω, (total r.p ω - Asym.mean k r.a r.b r.p - bothProj r.p ω) *
    bothProj r.p ω ∂pairLaw r.a r.b k) = 0
  bound : (∫ ω, (total r.p ω - Asym.mean k r.a r.b r.p - bothProj r.p ω)^2
    ∂pairLaw r.a r.b k) ≤ Asym.errBound k r.a r.b

def starRow (r : Row) : Row :=
  { r with p := Asym.star r.p
           hp := by unfold Asym.star; nlinarith [r.hp, r.hlt]
           hlt := by unfold Asym.star; nlinarith [sq_pos_of_pos (sub_pos.mpr r.hlt)] }

variable {k : ℕ} [NeZero k] {r : Row}

theorem total_L2 (k : ℕ) [NeZero k] (r : Row) :
    MemLp (total r.p) 2 (pairLaw r.a r.b k) := by
  let f := fun s : Label r.a r.b × Colors r.a r.b k ↦ Edge.M r s.1 s.2
  have hf : MemLp f 2 ((Edge.labelsLaw r).prod (Edge.colorsLaw k r)) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable f).aestronglyMeasurable).mpr
      Integrable.of_finite
  have he : f ∘ inputs =ᵐ[pairLaw r.a r.b k] total r.p := ae_M r
  exact (memLp_congr_ae he).mp (hf.comp_measurePreserving (inputs_preserving r))

theorem projection_L2 (k : ℕ) [NeZero k] (r : Row) :
    MemLp (bothProj r.p) 2 (pairLaw r.a r.b k) := by
  have hs : (fun ω : Pair r.a r.b k ↦ ∑ i, X r.p i ω) = bothProj r.p :=
    funext (X_sum r.p r.ha r.hb)
  rw [← hs]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (Input.memLp_Z (NeZero.pos k) r.hp r.hlt i).comp_measurePreserving times_preserving

theorem projection_centered (k : ℕ) [NeZero k] (r : Row) :
    (∫ ω, bothProj r.p ω ∂pairLaw r.a r.b k) = 0 := by
  have hs : (fun ω : Pair r.a r.b k ↦ ∑ i, X r.p i ω) = bothProj r.p :=
    funext (X_sum r.p r.ha r.hb)
  have hi (i : Vertex r.a r.b) : Integrable (X r.p i) (pairLaw r.a r.b k) :=
    ((Input.memLp_Z (NeZero.pos k) r.hp r.hlt i).comp_measurePreserving
      times_preserving).integrable (by norm_num)
  rw [← hs, integral_finsetSum _ (fun i _ ↦ hi i)]
  exact Finset.sum_eq_zero (fun i _ ↦ X_mean r.hp i)

theorem projection_square (k : ℕ) [NeZero k] (r : Row) :
    (∫ ω, (bothProj r.p ω)^2 ∂pairLaw r.a r.b k) = Asym.projection k r.a r.b r.p := by
  have h := proj_variance (k:=k) r.hp r.hlt r.ha r.hb
  rw [variance_eq_integral (projection_L2 k r).aemeasurable, projection_centered] at h
  simpa only [sub_zero] using h

/-- Orthogonal expansion requiring just two L² hypotheses. -/
theorem split_square {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (ho : (∫ ω, (f ω - g ω) * g ω ∂μ) = 0) :
    (∫ ω, (f ω)^2 ∂μ) =
    (∫ ω, (g ω)^2 ∂μ) + ∫ ω, (f ω - g ω)^2 ∂μ := by
  have hi : Integrable (fun ω ↦ (f ω - g ω)^2) μ := (hf.sub hg).integrable_sq
  have hj : Integrable (fun ω ↦ (f ω - g ω) * g ω) μ := (hf.sub hg).integrable_mul hg
  have he (ω : Ω) : f ω ^ 2 = (g ω ^ 2 + (f ω - g ω)^2) + 2*((f ω-g ω)*g ω) := by ring
  simp_rw [he]
  rw [integral_add, integral_add hg.integrable_sq hi, integral_const_mul, ho, mul_zero, add_zero]
  · exact hg.integrable_sq.add hi
  · exact hj.const_mul _

theorem Facts.true_mean (h : Facts k r) :
    Peaks281.mean k r = Asym.mean k r.a r.b r.p := (mean_eq r).trans h.avg

theorem Facts.total_expansion (h : Facts k r) :
    variance (total r.p) (pairLaw r.a r.b k) = Asym.projection k r.a r.b r.p +
      ∫ ω, (total r.p ω - Asym.mean k r.a r.b r.p - bothProj r.p ω)^2
        ∂pairLaw r.a r.b k := by
  have hi : MemLp (fun ω ↦ total r.p ω - Asym.mean k r.a r.b r.p) 2 (pairLaw r.a r.b k) :=
    (total_L2 k r).sub (memLp_const _)
  rw [variance_eq_integral (total_L2 k r).aemeasurable, h.avg, split_square hi
    (projection_L2 k r) h.orth, projection_square]

theorem Facts.total_upper (h : Facts k r) :
    variance (total r.p) (pairLaw r.a r.b k) ≤ Asym.projection k r.a r.b r.p +
      Asym.errBound k r.a r.b :=
  h.total_expansion.trans_le (add_le_add_right h.bound _)

theorem edge_mean_integral (k : ℕ) [NeZero k] (r : Row) :
    Combine.eQ k r =
      ∫ ω, total r.p ω - total (Asym.star r.p) ω ∂pairLaw r.a r.b k :=
  (integral_prod (Combine.W k r) (μ := Edge.labelsLaw r) (ν := Edge.colorsLaw k r)
    Integrable.of_finite).trans (integral_MQ r (fun _ q ↦ q))

theorem Facts.edge_mean (h : Facts k r) (hs : Facts k (starRow r)) :
    Combine.eQ k r = Combine.eqMean k r := by
  have hi : Integrable (total (Asym.star r.p)) (pairLaw r.a r.b k) :=
    (total_L2 k (starRow r)).integrable (by norm_num)
  rw [edge_mean_integral, integral_sub ((total_L2 k r).integrable (by norm_num)) hi, h.avg]
  exact congrArg (fun z ↦ Asym.mean k r.a r.b r.p - z) hs.avg

theorem edge_variance_integral (k : ℕ) [NeZero k] (r : Row) :
    Combine.vQ k r = variance (fun ω ↦ total r.p ω - total (Asym.star r.p) ω)
      (pairLaw r.a r.b k) := by
  have hm := inputs_preserving (k:=k) r
  have he := hm.variance_fun_comp (measurable_of_countable (Combine.W k r)).aemeasurable
  exact he.symm.trans (variance_congr (ae_Q r))

theorem variance_difference_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    variance (fun ω ↦ f ω - g ω) μ ≤ 2 * (variance f μ + variance g μ) := by
  have h := variance_nonneg (f + g) μ
  rw [variance_add hf hg] at h
  rw [variance_fun_sub hf hg]
  linarith only [h]

theorem edge_variance_le (k : ℕ) [NeZero k] (r : Row) :
    Combine.vQ k r ≤ 2 * (variance (total r.p) (pairLaw r.a r.b k) +
      variance (total (Asym.star r.p)) (pairLaw r.a r.b k)) :=
  (edge_variance_integral k r).trans_le
    (variance_difference_le (total_L2 k r) (total_L2 k (starRow r)))

theorem Facts.edge_variance (h : Facts k r) (hs : Facts k (starRow r)) :
    Combine.vQ k r ≤ Combine.vBound k r :=
  (edge_variance_le k r).trans
    (mul_le_mul_of_nonneg_left (add_le_add h.total_upper hs.total_upper) (by norm_num))

theorem equation_eleven (k : ℕ) [NeZero k] (r : Row) :
    variance (fun w ↦ r.p * Combine.W k r w) (Combine.input k r) ≤
      2 * r.p ^ 2 * (variance (total r.p) (pairLaw r.a r.b k) +
        variance (total (Asym.star r.p)) (pairLaw r.a r.b k)) := by
  rw [variance_const_mul, mul_comm (2 : ℝ) (r.p^2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (edge_variance_le k r) (sq_nonneg _)

theorem Facts.exact_remainder (h : Facts k r) (hs : Facts k (starRow r)) :
    varS k r - leading k r = ∫ ω, (total r.p ω - Asym.mean k r.a r.b r.p -
      bothProj r.p ω)^2 ∂pairLaw r.a r.b k := by
  have hi : Integrable (fun ω ↦ total r.p ω - total (Asym.star r.p) ω)
      (pairLaw r.a r.b k) :=
    ((total_L2 k r).sub (total_L2 k (starRow r))).integrable (by norm_num)
  have hj : MemLp (fun ω ↦ total r.p ω - Peaks281.mean k r) 2 (pairLaw r.a r.b k) :=
    (total_L2 k r).sub (memLp_const _)
  have he := h.total_expansion
  rw [variance_eq_integral (total_L2 k r).aemeasurable, h.avg] at he
  rw [variance_eq r, integral_add hi hj.integrable_sq, ← edge_mean_integral,
    h.edge_mean hs, h.true_mean, he, leading, Combine.eqMean]
  ring

theorem Facts.bounds (h : Facts k r) (hs : Facts k (starRow r)) :
    0 ≤ varS k r - leading k r ∧ varS k r - leading k r ≤ Combine.err k r := by
  rw [h.exact_remainder hs]
  exact ⟨integral_nonneg (fun _ ↦ sq_nonneg _), h.bound⟩

theorem Facts.scalar (h : Facts k r) (hs : Facts k (starRow r)) :
    Combine.ScalarFacts k r :=
  ⟨h.edge_mean hs, h.edge_variance hs, (h.bounds hs).1, (h.bounds hs).2,
    h.true_mean, h.bound⟩

def AllFacts : Prop := ∀ (k : ℕ) [NeZero k] (r : Row), Facts k r

theorem AllFacts.finite (h : AllFacts) : FiniteBounds :=
  fun k _ r ↦ (h k r).bounds (h k (starRow r))

theorem AllFacts.graph (h : AllFacts) : Combine.GraphFacts :=
  Combine.graph_of_marks (fun k _ r ↦ (h k r).scalar (h k (starRow r)))

theorem AllFacts.cf (h : AllFacts) : CFBridge :=
  Combine.cf_of_model (Combine.eventual_bounds h.graph)

theorem AllFacts.goal (h : AllFacts) : Goal281 :=
  assemble h.finite h.cf

theorem AllFacts.edge_bounded (h : AllFacts) {x : ℕ → Row} {l : ℝ} (hr : Regime x l)
    (k : ℕ) [NeZero k] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, (x i).p * Combine.vQ k (x i) ≤ B := by
  obtain ⟨B,hB,hb⟩ := Combine.eventual_bounds h.graph k x l hr
  exact ⟨B,hB,hb.mono (fun _ hrow ↦ hrow.2.1)⟩

theorem AllFacts.edge_concentration (h : AllFacts) {x : ℕ → Row} {l : ℝ} (hr : Regime x l)
    (k : ℕ) [NeZero k] :
    Tendsto (fun i ↦ variance (fun w ↦ (x i).p * Combine.W k (x i) w)
      (Combine.input k (x i))) atTop (𝓝 0) := by
  obtain ⟨B, _, hb⟩ := h.edge_bounded hr k
  have hs : Tendsto (fun i ↦ (x i).p * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using hr.2.2.2.2.1.mul_const B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall (fun i ↦ variance_nonneg _ _)) ?_
  filter_upwards [hb] with i hi
  rw [variance_const_mul, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (x i).hp.le

theorem edge_bias_decomposition (k : ℕ) [NeZero k] (r : Row) (c : ℝ) :
    (∫ w, (r.p * Combine.W k r w - c)^2 ∂Combine.input k r) =
      variance (fun w ↦ r.p * Combine.W k r w) (Combine.input k r) +
        (r.p * Combine.eQ k r - c)^2 := by
  let f := fun w ↦ r.p * Combine.W k r w
  have hm : MemLp (fun w ↦ f w - c) 2 (Combine.input k r) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  have hv := variance_eq_sub hm
  rw [variance_sub_const (measurable_of_countable f).aestronglyMeasurable c,
    integral_sub (Integrable.of_finite (f:=f)) (integrable_const _), integral_const] at hv
  have he : (∫ w, f w ∂Combine.input k r) = r.p * Combine.eQ k r :=
    integral_const_mul _ _
  rw [he] at hv
  simpa [Measure.real] using sub_eq_iff_eq_add.mp hv.symm

theorem AllFacts.edge_l2 (h : AllFacts) {x : ℕ → Row} {l : ℝ} (hr : Regime x l)
    (k : ℕ) [NeZero k] :
    Tendsto (fun i ↦ ∫ w, ((x i).p * Combine.W k (x i) w - Asym.edge k l)^2
      ∂Combine.input k (x i)) atTop (𝓝 0) := by
  have hs := (regime_asym k hr).edge_l2_limit (h.edge_concentration hr k)
  exact hs.congr (fun i ↦ by
    rw [edge_bias_decomposition, (h k (x i)).edge_mean (h k (starRow (x i)))]
    rfl)

end Peaks281.MarkBridge

-- Type and axiom checks
#check @Peaks281.MarkBridge.Facts
#print axioms Peaks281.MarkBridge.Facts
#check @Peaks281.MarkBridge.starRow
#print axioms Peaks281.MarkBridge.starRow
#check @Peaks281.MarkBridge.total_L2
#print axioms Peaks281.MarkBridge.total_L2
#check @Peaks281.MarkBridge.projection_L2
#print axioms Peaks281.MarkBridge.projection_L2
#check @Peaks281.MarkBridge.projection_centered
#print axioms Peaks281.MarkBridge.projection_centered
#check @Peaks281.MarkBridge.projection_square
#print axioms Peaks281.MarkBridge.projection_square
#check @Peaks281.MarkBridge.split_square
#print axioms Peaks281.MarkBridge.split_square
#check @Peaks281.MarkBridge.Facts.true_mean
#print axioms Peaks281.MarkBridge.Facts.true_mean
#check @Peaks281.MarkBridge.Facts.total_expansion
#print axioms Peaks281.MarkBridge.Facts.total_expansion
#check @Peaks281.MarkBridge.Facts.total_upper
#print axioms Peaks281.MarkBridge.Facts.total_upper
#check @Peaks281.MarkBridge.edge_mean_integral
#print axioms Peaks281.MarkBridge.edge_mean_integral
#check @Peaks281.MarkBridge.Facts.edge_mean
#print axioms Peaks281.MarkBridge.Facts.edge_mean
#check @Peaks281.MarkBridge.edge_variance_integral
#print axioms Peaks281.MarkBridge.edge_variance_integral
#check @Peaks281.MarkBridge.variance_difference_le
#print axioms Peaks281.MarkBridge.variance_difference_le
#check @Peaks281.MarkBridge.edge_variance_le
#print axioms Peaks281.MarkBridge.edge_variance_le
#check @Peaks281.MarkBridge.Facts.edge_variance
#print axioms Peaks281.MarkBridge.Facts.edge_variance
#check @Peaks281.MarkBridge.equation_eleven
#print axioms Peaks281.MarkBridge.equation_eleven
#check @Peaks281.MarkBridge.Facts.exact_remainder
#print axioms Peaks281.MarkBridge.Facts.exact_remainder
#check @Peaks281.MarkBridge.Facts.bounds
#print axioms Peaks281.MarkBridge.Facts.bounds
#check @Peaks281.MarkBridge.Facts.scalar
#print axioms Peaks281.MarkBridge.Facts.scalar
#check @Peaks281.MarkBridge.AllFacts
#print axioms Peaks281.MarkBridge.AllFacts
#check @Peaks281.MarkBridge.AllFacts.finite
#print axioms Peaks281.MarkBridge.AllFacts.finite
#check @Peaks281.MarkBridge.AllFacts.graph
#print axioms Peaks281.MarkBridge.AllFacts.graph
#check @Peaks281.MarkBridge.AllFacts.cf
#print axioms Peaks281.MarkBridge.AllFacts.cf
#check @Peaks281.MarkBridge.AllFacts.goal
#print axioms Peaks281.MarkBridge.AllFacts.goal
#check @Peaks281.MarkBridge.AllFacts.edge_bounded
#print axioms Peaks281.MarkBridge.AllFacts.edge_bounded
#check @Peaks281.MarkBridge.AllFacts.edge_concentration
#print axioms Peaks281.MarkBridge.AllFacts.edge_concentration
#check @Peaks281.MarkBridge.edge_bias_decomposition
#print axioms Peaks281.MarkBridge.edge_bias_decomposition
#check @Peaks281.MarkBridge.AllFacts.edge_l2
#print axioms Peaks281.MarkBridge.AllFacts.edge_l2
