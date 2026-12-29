import Combine
open Peaks281 MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace Peaks281.Combine

def eqMean (k : ℕ) (r : Row) :=
  Asym.mean k r.a r.b r.p - Asym.mean k r.a r.b (Asym.star r.p)
def proj (k : ℕ) (r : Row) := Asym.projection k r.a r.b r.p
def err (k : ℕ) (r : Row) := Asym.errBound k r.a r.b
def amplitude (r : Row) :=
  1 + (r.a : ℝ)/r.b + (r.b : ℝ)/r.a
def vBound (k : ℕ) (r : Row) :=
  2 * ((proj k r + err k r) +
    (Asym.projection k r.a r.b (Asym.star r.p) + err k r))

/-- A strictly finite list of hypotheses, with no bound assumed uniform in n. -/
def GraphFacts : Prop :=
  ∀ (k : ℕ) [NeZero k] (r : Row),
    eQ k r = eqMean k r ∧ vQ k r ≤ vBound k r ∧
    0 ≤ varS k r - leading k r ∧ varS k r - leading k r ≤ err k r ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (u : Ω → Inp k r) (X : Vertex r.a r.b → Ω → ℝ),
      IsProbabilityMeasure μ ∧ Measurable u ∧ μ.map u = input k r ∧
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
      (∀ i, ∀ᵐ w ∂μ, |X i w| ≤ amplitude r) ∧ (∀ i, ∫ w, X i w ∂μ = 0) ∧
      projectionVar μ X = proj k r ∧
      Integrable (fun w => (Y k r (u w) - total X w)^2) μ ∧
      (∫ w, (Y k r (u w) - total X w)^2 ∂μ) ≤ err k r

lemma graph_row (h : GraphFacts) (k : ℕ) [NeZero k] (r : Row) {B : ℝ}
    (he : r.p * eqMean k r ≤ B) (hv : r.p * vBound k r ≤ B)
    (ha : amplitude r ≤ B) (hp : r.p * proj k r ≤ B) (hr : err k r ≤ B) :
    RowEvidence k r B := by
  obtain ⟨heq,hv',hl,hu,Ω,m,μ,u,X,hm,hm',hmap,hx,hi,hb,h₀,hp',hiR,hr'⟩ := h k r
  refine ⟨by rwa [heq], (mul_le_mul_of_nonneg_left hv' r.hp.le).trans hv,
    Ω, m, μ, u, X, hm, hm', hmap, hx, hi, fun i => (hb i).mono (fun _ h => h.trans ha),
    h₀, by rwa [hp'], hiR, hr'.trans hr, ?_⟩
  rw [hp',heq,add_comm (proj k r),show eqMean k r + proj k r = leading k r from rfl,
    abs_of_nonneg hl]
  exact hu.trans hr

lemma bdd {f : ℕ → ℝ} {l : ℝ} (h : Tendsto f atTop (𝓝 l)) :
    ∃ B : ℝ, ∀ᶠ i in atTop, f i ≤ B :=
  ⟨l+1,(h.eventually (gt_mem_nhds (show l < l+1 by linarith))).mono fun _ h => h.le⟩

lemma eventual_bounds (h : GraphFacts) : ModelBounds := by
  intro k _ x l hreg
  have s := regime_asym k hreg
  have hg := s.star_ratio.mul s.hstar.projection_limit
  have hd := (((s.projection_limit.add s.errBound_limit).add
    (hg.add s.errBound_limit)).const_mul 2)
  have hv := hd.congr (f₂ := fun i => (x i).p * vBound k (x i))
    (fun i => by
      dsimp [vBound, proj, err]
      have hp : Asym.star (x i).p ≠ 0 := (s.hstar.hp i).ne'
      field_simp)
  have ha := ((tendsto_const_nhds (x := (1 : ℝ))).add s.hratio).add
    (s.hother.div s.hfrac s.hl.ne')
  have hf := ha.congr (f₂ := fun i => amplitude (x i)) (fun i => by
    dsimp [amplitude, Asym.ratio]
    rw [div_div_div_cancel_right₀ (s.hnum i).ne'])
  have hr := ((Asym.bound_limit s.hnum s.hn (sub_pos.mpr s.hl1) s.hfrac s.hother k).add
    (Asym.bound_limit s.hnum s.hn s.hl s.hother s.hfrac k)).const_mul 2
  obtain ⟨E,hE⟩ := bdd s.edge_limit
  obtain ⟨V,hV⟩ := bdd hv
  obtain ⟨A,hA⟩ := bdd hf
  obtain ⟨P,hP⟩ := bdd s.projection_limit
  obtain ⟨R,hR⟩ := bdd hr
  refine ⟨max 0 (max E (max V (max A (max P R)))), le_max_left _ _, ?_⟩
  filter_upwards [hE,hV,hA,hP,hR] with i he hv ha hp hr
  exact graph_row h k (x i) (le_max_of_le_right (le_max_of_le_left he))
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left hv)))
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ha))))
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left hp)))))
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right hr)))))

theorem goal_of_finite_graph_facts (h : GraphFacts) : Goal281 :=
  assemble_model (fun k _ r => ⟨(h k r).2.2.1, (h k r).2.2.2.1⟩) (eventual_bounds h)

#check goal_of_finite_graph_facts
#check cf_of_model
#check assemble_model
#print GraphFacts
#print axioms graph_row
#print axioms eventual_bounds
#print axioms goal_of_finite_graph_facts
end Peaks281.Combine
end
