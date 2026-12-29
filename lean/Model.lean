import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Data.Fintype.Perm

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace Peaks281

abbrev Vertex (a b : ℕ) := Fin a ⊕ Fin b
abbrev Label (a b : ℕ) := Vertex a b ≃ Fin (a + b)
abbrev Edges (a b : ℕ) := Fin a × Fin b → Bool
abbrev Colors (a b k : ℕ) := Vertex a b → Fin k
abbrev Sample (a b k : ℕ) := Label a b × Colors a b k × Edges a b
variable {a b k : ℕ}

instance labelSpace : MeasurableSpace (Label a b) := ⊤
instance labelDiscrete : MeasurableSingletonClass (Label a b) := ⟨fun _ ↦ trivial⟩
instance labelInhabited : Nonempty (Label a b) := ⟨finSumFinEquiv⟩

def joined (e : Edges a b) : Vertex a b → Vertex a b → Prop
  | .inl i, .inr j => e (i,j) = true
  | .inr j, .inl i => e (i,j) = true
  | _, _ => False

def peak (ω : Sample a b k) (v : Vertex a b) : Prop :=
  ∀ w, joined ω.2.2 v w → ω.2.1 v = ω.2.1 w → ω.1 w ≤ ω.1 v

open Classical in
def count (ω : Sample a b k) : ℝ := ∑ v, if peak ω v then (1 : ℝ) else 0

structure Row where
  a : ℕ
  b : ℕ
  ha : 0 < a
  hb : 0 < b
  p : ℝ
  hp : 0 < p
  hlt : p < 1

def Row.n (r : Row) : ℝ := (r.a : ℝ) + r.b
def Row.coin (r : Row) : Measure Bool :=
  bernoulliMeasure true false ⟨r.p, r.hp.le, r.hlt.le⟩
def law (k : ℕ) (r : Row) : Measure (Sample r.a r.b k) :=
  (uniformOn Set.univ).prod ((Measure.pi fun _ ↦ uniformOn Set.univ).prod
    (Measure.pi fun _ ↦ r.coin))
instance coinProbability (r : Row) : IsProbabilityMeasure r.coin := by
  unfold Row.coin
  infer_instance
instance lawProbability [NeZero k] (r : Row) : IsProbabilityMeasure (law k r) := by
  unfold law
  infer_instance

def mean (k : ℕ) (r : Row) := ∫ ω, count ω ∂law k r
def varS (k : ℕ) (r : Row) := variance count (law k r)
def standard (k : ℕ) (r : Row) (ω : Sample r.a r.b k) :=
  (count ω - mean k r) / Real.sqrt (varS k r)

def V (k : ℕ) (l : ℝ) : ℝ :=
  let d := (2*l-1)^2 / (l*(1-l))
  k / 2 * (d^2 + 6*d + 2)

def Regime (x : ℕ → Row) (l : ℝ) : Prop :=
  0 < l ∧ l < 1 ∧ Tendsto (fun i ↦ (x i).n) atTop atTop ∧
  Tendsto (fun i ↦ ((x i).a : ℝ) / (x i).n) atTop (𝓝 l) ∧
  Tendsto (fun i ↦ (x i).p) atTop (𝓝 0) ∧
  Tendsto (fun i ↦ (x i).n * (x i).p) atTop atTop

def Goal281 : Prop :=
  ∀ (k : ℕ) [NeZero k] (x : ℕ → Row) (l : ℝ), Regime x l →
    (∀ i, 0 < varS k (x i)) ∧ 0 < V k l ∧
    Tendsto (fun i ↦ (x i).p * varS k (x i)) atTop (𝓝 (V k l)) ∧
    TendstoInDistribution (fun i ↦ standard k (x i)) atTop (id : ℝ → ℝ)
      (fun i ↦ law k (x i)) (gaussianReal 0 1)

theorem V_pos [NeZero k] {l : ℝ} (hl : 0 < l) (hu : l < 1) : 0 < V k l := by
  unfold V
  have := sub_pos.mpr hu
  dsimp
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  positivity
end Peaks281
