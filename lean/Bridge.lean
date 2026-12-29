import Normal
import Asym

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace Peaks281

def leading (k : ℕ) (r : Row) : ℝ :=
  (Asym.mean k r.a r.b r.p - Asym.mean k r.a r.b (Asym.star r.p)) +
    Asym.projection k r.a r.b r.p

/-- Precisely the two finite inequalities still needed from the graph projection argument. -/
def FiniteBounds : Prop :=
  ∀ (k : ℕ) [NeZero k] (r : Row),
    0 ≤ varS k r - leading k r ∧ varS k r - leading k r ≤ Asym.errBound k r.a r.b

/-- The uniform compact-frequency estimate for the graph statistic. -/
def CFBridge : Prop :=
  ∀ (k : ℕ) [NeZero k] (x : ℕ → Row) (l : ℝ), Regime x l → LocalEstimate k x

theorem regime_asym {x : ℕ → Row} {l : ℝ} (k : ℕ) [NeZero k] (h : Regime x l) :
    Asym.Regime k (fun i ↦ (x i).a) (fun i ↦ (x i).b) (fun i ↦ (x i).p) l := by
  obtain ⟨hl,hu,hn,hf,hp,hg⟩ := h
  exact ⟨Nat.pos_of_ne_zero (NeZero.ne k), fun i ↦ (x i).ha, fun i ↦ (x i).hb,
    fun i ↦ (x i).hp, fun i ↦ (x i).hlt, hl, hu, hn, hg, hp, hf⟩

theorem variance_of_bounds (hb : FiniteBounds)
    {x : ℕ → Row} {l : ℝ} (k : ℕ) [NeZero k] (h : Regime x l) :
    Tendsto (fun i ↦ (x i).p * varS k (x i)) atTop (𝓝 (V k l)) := by
  have he : V k l = Asym.total k l := by
    unfold Asym.total V
    rw [Asym.diff_identity h.1 h.2.1]
  rw [he]
  exact (regime_asym k h).variance_limit
    (R := fun i ↦ varS k (x i) - leading k (x i)) (V := fun i ↦ varS k (x i))
    (fun i ↦ (hb k (x i)).1) (fun i ↦ (hb k (x i)).2)
    (fun i ↦ by unfold leading; ring)

theorem assemble (hb : FiniteBounds) (he : CFBridge) : Goal281 := by
  intro k _ x l h
  have hv := variance_of_bounds hb k h
  exact ⟨fun i ↦ var_pos (x i) k, V_pos h.1 h.2.1, hv, normal_of_estimate h hv (he k x l h)⟩
end Peaks281
