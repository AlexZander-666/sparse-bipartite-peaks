import Shared

open MeasureTheory Peaks281.Asym
noncomputable section
namespace Peaks281.Moments

theorem iid_shift {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a : ℕ) {d : X → ℝ} {m : ℝ} (hd : MemLp d 2 μ) (hm : ∫ x, d x ∂μ = m) (s : ℝ) :
    (∫ x, (total a (fun z ↦ d z - m) x + s)^2 ∂row μ a) ≤
    a * (∫ z, d z ^2 ∂μ) + s^2 := by
  have hc : MemLp (fun z ↦ d z - m) 2 μ := hd.sub (memLp_const m)
  have hi := hd.integrable (by norm_num)
  have hz : (∫ z, d z - m ∂μ) = 0 := by
    rw [integral_sub hi (integrable_const _), hm, integral_const, probReal_univ, one_smul, sub_self]
  have hdc : (∫ z, (d z - m)^2 ∂μ) ≤ ∫ z, d z^2 ∂μ := by
    have hh : Integrable (fun z ↦ d z^2 - 2 * d z * m) μ :=
      hd.integrable_sq.sub ((hi.const_mul 2).mul_const _)
    simp_rw [sub_sq]
    rw [integral_add hh (integrable_const _), integral_sub hd.integrable_sq
      ((hi.const_mul _).mul_const _), integral_mul_const, integral_const_mul, hm,
      integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg m]
  have ht := total_L2 μ a hc
  have ht' := ht.integrable (by norm_num)
  have hl : Integrable (fun x ↦ (total a (fun z ↦ d z - m) x)^2 +
      2 * (total a (fun z ↦ d z - m) x) * s) (row μ a) :=
    ht.integrable_sq.add ((ht'.const_mul 2).mul_const _)
  simp_rw [add_sq]
  rw [integral_add hl (integrable_const _), integral_add ht.integrable_sq
    ((ht'.const_mul _).mul_const _), integral_mul_const, integral_const_mul,
    total_int μ a hc, hz, total_square μ a hc hz, integral_const, probReal_univ, one_smul,
    mul_zero,mul_zero,zero_mul,add_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left hdc (Nat.cast_nonneg a)) le_rfl
end Peaks281.Moments

namespace Peaks281.Proj
variable {k a b : ℕ} [NeZero k] {θ : ℝ}

def gap (θ : ℝ) (x : Mark k) (y : Fin b → Mark k) :=
  Moments.F (L θ) b x y - kernel k θ b x.1

def rest (θ : ℝ) (x : Fin a → Mark k) (y : Fin b → Mark k) :=
  (∑ i, gap θ (x i) y) - a * Moments.total b (liftOne k b θ) y

theorem fixed_y (ht : 0 < θ) (hu : θ < 1) (a : ℕ) (y : Fin b → Mark k) :
    (∫ x, rest θ x y ^2 ∂Moments.row (law k) a) ≤
    a * (∫ u, gap θ u y ^2 ∂law k) + (a * remH k b θ y)^2 := by
  have hk := NeZero.pos k
  have hf : MemLp (fun x ↦ Moments.F (L θ) b x y) 2 (law k) :=
    MemLp.of_bound (Moments.F_meas _ b (measurable_L θ) measurable_id
      measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ Moments.norm_F _ _ (norm_L ht hu) x y)
  have hg : MemLp (fun x : Mark k ↦ kernel k θ b x.1) 2 (law k) := by
    refine MemLp.of_bound (kernel_int (k:=k) ht hu b).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun x ↦ by
      have h := kernel_base hk ht hu x.1.property.1 x.1.property.2
      rw [Real.norm_of_nonneg (show 0 ≤ kernel k θ b x.1 from pow_nonneg h.1 _)]
      exact pow_le_one₀ h.1 h.2
  have hm : (∫ x, gap θ x y ∂law k) = Moments.H (law k) (L θ) b y - mu k θ b := by
    unfold gap
    rw [integral_sub (hf.integrable (by norm_num)) (hg.integrable (by norm_num)),
      first_coordinate (kernel k θ b), kernel_mu hk ht]
    rfl
  have hd : MemLp (fun x ↦ gap θ x y) 2 (law k) := hf.sub hg
  apply le_trans (le_of_eq _) (Moments.iid_shift _ a hd hm (a * remH k b θ y))
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  unfold rest remH Moments.total
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

abbrev sides (a b k : ℕ) [NeZero k] :=
  (Moments.row (law k) a).prod (Moments.row (law k) b)

omit [NeZero k] in
theorem gap_meas (θ : ℝ) :
    Measurable (Function.uncurry (gap (k := k) (b := b) θ)) := by
  apply Measurable.sub (Moments.F_meas _ b (measurable_L θ) measurable_fst measurable_snd)
  exact (kernel_continuous k θ b).measurable.comp
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))

theorem gap_norm (ht : 0 < θ) (hu : θ < 1) (x : Mark k) (y : Fin b → Mark k) :
    ‖gap θ x y‖ ≤ 2 := by
  have hk := kernel_base (NeZero.pos k) ht hu x.1.property.1 x.1.property.2
  have hg : ‖kernel k θ b x.1‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ kernel k θ b x.1 from pow_nonneg hk.1 _)]
    exact pow_le_one₀ hk.1 hk.2
  exact (norm_sub_le _ _).trans ((add_le_add (Moments.norm_F _ _ (norm_L ht hu) x y)
    hg).trans (by norm_num))

theorem rest_L2 (ht : 0 < θ) (hu : θ < 1) (hb : 0 < b) :
    MemLp (Function.uncurry (rest θ)) 2 (sides a b k) := by
  have hi (i : Fin a) :
      MemLp (fun z ↦ gap θ (z.1 i) z.2) 2 (sides a b k) := by
    have hg : Measurable (fun z : (Fin a → Mark k) × (Fin b → Mark k) ↦ gap θ (z.1 i) z.2) :=
      (Moments.F_meas (L θ) b (measurable_L θ) ((measurable_pi_apply i).comp measurable_fst)
        measurable_snd).sub ((kernel_continuous k θ b).measurable.comp
          (measurable_subtype_coe.comp (measurable_fst.comp
            ((measurable_pi_apply i).comp measurable_fst))))
    exact MemLp.of_bound hg.aestronglyMeasurable 2
      (ae_of_all _ fun z ↦ gap_norm ht hu (z.1 i) z.2)
  have hm : MemLp (fun z ↦ Moments.total b (liftOne k b θ) z.2) 2 (sides a b k) :=
    (Moments.total_L2 (law k) b (lift_lp ht hu hb)).comp_snd _
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hi i).sub (hm.const_mul (a : ℝ))

theorem shore_bound (ht : 0 < θ) (hu : θ < 1) (hb : 0 < b) :
    (∫ z, rest θ z.1 z.2 ^ 2 ∂sides a b k) ≤ bound k a b := by
  have hi : Integrable (fun z ↦ rest θ z.1 z.2 ^ 2) (sides a b k) :=
    (rest_L2 ht hu hb).integrable_sq
  have hg : Integrable (fun z ↦ gap θ z.1 z.2 ^ 2)
      ((law k).prod (Moments.row (law k) b)) :=
    (MemLp.of_bound (gap_meas θ).aestronglyMeasurable 2
      (ae_of_all _ fun z ↦ gap_norm ht hu _ _)).integrable_sq
  have hh : MemLp (remH k b θ) 2 (Moments.row (law k) b) :=
    ((H_lp ht hu).sub (memLp_const _)).sub (Moments.total_L2 _ _ (lift_lp ht hu hb))
  have hgg : Integrable (fun y ↦ ∫ u, gap θ u y ^ 2 ∂law k) (Moments.row (law k) b) :=
    hg.integral_prod_right
  have hpp : Integrable (fun y ↦ (a * remH k b θ y)^2) (Moments.row (law k) b) :=
    (hh.const_mul (a : ℝ)).integrable_sq
  rw [integral_prod_symm _ hi]
  refine (integral_mono hi.integral_prod_right ((hgg.const_mul (a : ℝ)).add hpp)
    (fixed_y ht hu a)).trans ?_
  change (∫ y, a * (∫ u, gap θ u y ^ 2 ∂law k) + (a * remH k b θ y)^2
    ∂Moments.row (law k) b) ≤ _
  rw [integral_add (hgg.const_mul _) hpp, integral_const_mul,
    ← integral_integral_swap (f := fun x y ↦ gap θ x y ^2) hg]
  simp_rw [mul_pow, integral_const_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (F_fluctuation (k:=k) ht hu hb)
    (Nat.cast_nonneg a)) (mul_le_mul_of_nonneg_left (H_residual (k:=k) ht hu hb)
    (sq_nonneg (a : ℝ))))
  unfold bound
  exact le_of_eq (by ring)
end Peaks281.Proj
