import Remainder
import Variance
import Orthog

/-! The unconditional theorem on the original finite graph law. -/
namespace Peaks281

open MarkBridge

theorem finite_graph : AllFacts := by
  intro k inst r
  exact ⟨total_mean r.hp r.hlt r.a r.b, orthog r.hp r.hlt r.ha r.hb,
    residual_bound r.hp r.hlt r.ha r.hb⟩

theorem sparse_bipartite_peaks : Goal281 := finite_graph.goal

end Peaks281
#print Peaks281.Goal281
#check @Peaks281.sparse_bipartite_peaks
#print axioms Peaks281.finite_graph
#print axioms Peaks281.sparse_bipartite_peaks
