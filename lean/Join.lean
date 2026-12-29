import Finite
import MarkBridge

/-! Transfer the marked projection onto the finite graph law.
    The only outstanding assumptions here are explicit scalar moment identities or inequalities. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Peaks281.Combine
open MarkBridge

lemma amplitude_pointwise (k : ℕ) [NeZero k] (r : Row)
    (v : Vertex r.a r.b) (ω : Pair r.a r.b k) :
    |X r.p v ω| ≤ amplitude r :=
  have ht : times ω v ∈ Set.Icc (0 : ℝ) 1 := (joinMarks ω v).1.property
  have hr : 0 < (r.a : ℝ) / r.b :=
    div_pos (Nat.cast_pos.mpr r.ha) (Nat.cast_pos.mpr r.hb)
  have hn := inv_nonneg.mpr hr.le
  have hf : |Input.wave k r.a r.b r.p (times ω v)| ≤ 1 + ((r.a : ℝ) / r.b)⁻¹ :=
    (abs_sub _ _).trans (add_le_add (Asym.centered_bound (NeZero.pos k) r.hp r.hlt r.b ht.1 ht.2)
      (by
        rw [abs_mul, abs_of_nonneg hn]
        exact mul_le_of_le_one_right hn
          (Asym.centered_bound (NeZero.pos k) r.hp r.hlt r.a ht.1 ht.2)))
  have hw : |Input.weight v| * (1 + ((r.a : ℝ) / r.b)⁻¹) ≤ amplitude r := by
    unfold amplitude
    rw [← inv_div (r.a : ℝ) (r.b : ℝ)]
    cases v with
    | inl i =>
      rw [Input.weight, abs_one, one_mul]
      linarith
    | inr j =>
      rw [Input.weight, abs_neg, abs_of_pos hr, mul_add, mul_one, mul_inv_cancel₀ hr.ne']
      linarith
  calc
  _ = |Input.weight v| * |Input.wave k r.a r.b r.p (times ω v)| := abs_mul _ _
  _ ≤ _ := (mul_le_mul_of_nonneg_left hf (abs_nonneg _)).trans hw

lemma projection_remainder (k : ℕ) [NeZero k] (r : Row)
    (hm : mean k r = Asym.mean k r.a r.b r.p)
    (hR : (∫ ω, (MarkBridge.total r.p ω - Asym.mean k r.a r.b r.p -
      bothProj r.p ω)^2 ∂pairLaw r.a r.b k) ≤ err k r) :
    (∫ ω, (Y k r (inputs ω) - Combine.total (X r.p) ω)^2 ∂pairLaw r.a r.b k) ≤ err k r :=
  (residual_eq (k := k) r).trans_le (by rw [hm]; exact hR)

/-- The six scalar statements needed at each fixed pair of shores. -/
def ScalarFacts (k : ℕ) [NeZero k] (r : Row) : Prop :=
  eQ k r = eqMean k r ∧
  vQ k r ≤ vBound k r ∧
  0 ≤ varS k r - leading k r ∧
  varS k r - leading k r ≤ err k r ∧
  mean k r = Asym.mean k r.a r.b r.p ∧
  (∫ ω, (MarkBridge.total r.p ω - Asym.mean k r.a r.b r.p -
    bothProj r.p ω)^2 ∂pairLaw r.a r.b k) ≤ err k r

theorem graph_of_marks (h : ∀ (k : ℕ) [NeZero k] (r : Row), ScalarFacts k r) :
    GraphFacts := by
  intro k _ r
  obtain ⟨he,hv,hl,hu,hm,hR⟩ := h k r
  have hi := inputs_preserving (k := k) r
  exact ⟨he, hv, hl, hu, Pair r.a r.b k, inferInstance, pairLaw r.a r.b k,
    inputs, X r.p, inferInstance, hi.measurable, hi.map_eq, X_measurable r.p,
    X_independent r.p, fun v => Filter.Eventually.of_forall (amplitude_pointwise k r v),
    X_mean r.hp, X_var_sum r.hp r.hb, residual_integrable r,
    projection_remainder k r hm hR⟩

theorem goal_of_marks (h : ∀ (k : ℕ) [NeZero k] (r : Row), ScalarFacts k r) :
    Goal281 :=
  goal_of_finite_graph_facts (graph_of_marks h)

#print ScalarFacts
#check graph_of_marks
#check goal_of_marks
#print axioms amplitude_pointwise
#print axioms projection_remainder
#print axioms graph_of_marks
#print axioms goal_of_marks
#eval Lean.versionString
end Peaks281.Combine
end
