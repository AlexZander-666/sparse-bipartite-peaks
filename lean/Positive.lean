import Model
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Peaks281

theorem coin_true (r : Row) : r.coin.real {true} = r.p :=
  bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)

theorem coin_false (r : Row) : r.coin.real {false} = 1 - r.p :=
  bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl

theorem atom (r : Row) (k : ℕ) (w : Sample r.a r.b k) : law k r {w} ≠ 0 := by
  obtain ⟨s,c,e⟩ := w
  have hc : ∀ t : Bool, r.coin {t} ≠ 0 := by
    intro t ht
    have hr : r.coin.real {t} = 0 := by simp [Measure.real, ht]
    cases t
    · rw [coin_false] at hr
      exact (sub_pos.mpr r.hlt).ne' hr
    · rw [coin_true] at hr
      exact r.hp.ne' hr
  have hu : ∀ {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
      [Fintype α] (x : α), uniformOn Set.univ {x} ≠ 0 := by
    intro α m h f x
    rw [uniformOn_univ, Measure.count_singleton]
    exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.natCast_ne_top _⟩
  rw [law, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton]
  exact mul_ne_zero (hu s) (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu (c i))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc (e i)))

theorem var_pos (r : Row) (k : ℕ) [NeZero k] : 0 < varS k r := by
  classical
  refine lt_of_le_of_ne (variance_nonneg _ _) ?_
  intro hz
  have he := ae_iff_of_countable.mp
    (ae_eq_integral_of_variance_eq_zero (X := count) (μ := law k r)
      MemLp.of_discrete hz.symm)
  let w : Bool → Sample r.a r.b k := fun u ↦ (finSumFinEquiv, fun _ ↦ 0, fun _ ↦ u)
  have hf (v : Vertex r.a r.b) : peak (w false) v := by
    intro x
    cases v <;> cases x <;> simp [joined, w]
  let i : Fin r.a := ⟨0, r.ha⟩
  let j : Fin r.b := ⟨0, r.hb⟩
  have ht : ¬ peak (w true) (.inl i) := by
    intro h
    have hh := h (.inr j) rfl rfl
    change (finSumFinEquiv (Sum.inr j) : Fin (r.a+r.b)) ≤ finSumFinEquiv (Sum.inl i) at hh
    have hh' := Fin.le_def.mp hh
    simp [i,j] at hh'
    exact r.ha.ne' hh'
  have hlt : count (w true) < count (w false) := by
    unfold count
    apply Finset.sum_lt_sum
    · intro v _
      simp only [if_pos (hf v)]
      split <;> norm_num
    · exact ⟨.inl i, Finset.mem_univ _, by simp [ht,hf]⟩
  exact hlt.ne ((he _ (atom r k _)).trans (he _ (atom r k _)).symm)
end Peaks281
