import MarkBridge
import Coordinates
import MarkMoments

/-! One-shore averaging and the single-coordinate cancellation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Function
open scoped unitInterval
namespace Peaks281.MarkBridge
open Asym

variable {k a b : ℕ} [NeZero k] {θ : ℝ}

abbrev row (k n : ℕ) [NeZero k] := Moments.row (Proj.law k) n
def G (θ : ℝ) (m : ℕ) (x : Proj.Mark k) := centered k θ m x.1
def GS (θ : ℝ) (m : ℕ) (x : Fin a → Proj.Mark k) := ∑ i, G θ m (x i)
def R (θ : ℝ) (ω : Pair a b k) :=
  shore θ ω.1 ω.2 - (a : ℝ) * mu k θ b - shoreProj θ ω.1 ω.2
def J (θ : ℝ) (y : Fin b → Proj.Mark k) := Moments.H (Proj.law k) (Proj.L θ) b y

omit [NeZero k] in
theorem G_meas (θ : ℝ) (m : ℕ) : Measurable (G (k := k) θ m) :=
  ((kernel_continuous k θ m).measurable.comp
    (measurable_subtype_coe.comp measurable_fst)).sub measurable_const

theorem G_bound (ht : 0 < θ) (hu : θ < 1) (m : ℕ) (x : Proj.Mark k) :
    ‖G θ m x‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact centered_bound (NeZero.pos k) ht hu m x.1.property.1 x.1.property.2

theorem G_mean (ht : 0 < θ) (m : ℕ) : (∫ x, G θ m x ∂Proj.law k) = 0 := by
  unfold G
  rw [Proj.first_coordinate (centered k θ m), ← Input.clock_interval]
  exact Input.centered_mean (NeZero.pos k) ht m

section Lp
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable (ht : 0 < θ) (hu : θ < 1)
include ht hu

theorem G_lp (m : ℕ) {f : Ω → Proj.Mark k} (hf : Measurable f) :
    MemLp (fun w ↦ G θ m (f w)) 2 ν :=
  MemLp.of_bound ((G_meas θ m).comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ G_bound ht hu m _)

theorem GS_lp (m : ℕ) {f : Ω → Fin a → Proj.Mark k} (hf : Measurable f) :
    MemLp (fun w ↦ GS θ m (f w)) 2 ν :=
  memLp_finsetSum Finset.univ fun i _ ↦ G_lp ht hu m ((measurable_pi_apply i).comp hf)

omit [NeZero k] in
theorem F_lp {f : Ω → Proj.Mark k} {g : Ω → Fin b → Proj.Mark k}
    (hf : Measurable f) (hg : Measurable g) :
    MemLp (fun w ↦ Moments.F (Proj.L θ) b (f w) (g w)) 2 ν :=
  MemLp.of_bound (Moments.F_meas (Proj.L θ) b (Proj.measurable_L θ) hf hg).aestronglyMeasurable
    1 (ae_of_all _ fun _ ↦ Moments.norm_F _ _ (Proj.norm_L ht hu) _ _)

omit [NeZero k] in
theorem shore_lp {f : Ω → Fin a → Proj.Mark k} {g : Ω → Fin b → Proj.Mark k}
    (hf : Measurable f) (hg : Measurable g) :
    MemLp (fun w ↦ shore θ (f w) (g w)) 2 ν :=
  memLp_finsetSum Finset.univ fun i _ ↦ F_lp ht hu ((measurable_pi_apply i).comp hf) hg

theorem R_lp {f : Ω → Fin a → Proj.Mark k} {g : Ω → Fin b → Proj.Mark k}
    (hf : Measurable f) (hg : Measurable g) :
    MemLp (fun w ↦ R θ (f w, g w)) 2 ν :=
  ((shore_lp ht hu hf hg).sub (memLp_const _)).sub
    ((GS_lp ht hu b hf).sub ((GS_lp ht hu b hg).const_mul _))

end Lp

theorem G_row_mean (ht : 0 < θ) (m : ℕ) (i : Fin a) :
    (∫ x, G θ m (x i) ∂row k a) = 0 :=
  (integral_comp_eval (μ := fun _ : Fin a ↦ Proj.law k) (i := i)
    (G_meas θ m).aestronglyMeasurable).trans (G_mean ht m)

theorem GS_mean (ht : 0 < θ) (hu : θ < 1) (m n : ℕ) :
    (∫ x, GS θ m x ∂row k n) = 0 := by
  unfold GS
  rw [integral_finsetSum _ (fun i _ ↦
    (G_lp ht hu m (measurable_pi_apply i)).integrable (by norm_num))]
  exact Finset.sum_eq_zero fun i _ ↦ G_row_mean ht m i

theorem GS_pin (ht : 0 < θ) (hu : θ < 1) (m : ℕ) (j : Fin b) :
    (∫ y, GS θ b y * G θ m (y j) ∂row k b) =
    ∫ x, G θ b x * G θ m x ∂Proj.law k := by
  have hi : iIndepFun (fun (i : Fin b) (y : Fin b → Proj.Mark k) ↦ y i) (row k b) :=
    iIndepFun_pi (μ := fun _ : Fin b ↦ Proj.law k) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id.aemeasurable)
  simp only [GS, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ ↦
    (G_lp ht hu b (measurable_pi_apply i)).integrable_mul
      (G_lp ht hu m (measurable_pi_apply j)))]
  refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ?_).trans ?_
  · intro i _ hij
    have h := (hi.indepFun hij).comp (G_meas θ b) (G_meas θ m)
    have e := h.integral_fun_mul_eq_mul_integral
      ((G_meas θ b).comp (measurable_pi_apply i)).aestronglyMeasurable
      ((G_meas θ m).comp (measurable_pi_apply j)).aestronglyMeasurable
    simp only [comp_apply, G_row_mean ht, zero_mul] at e
    exact e
  · exact integral_comp_eval (μ := fun _ : Fin b ↦ Proj.law k) (i := j)
      ((G_meas θ b).mul (G_meas θ m)).aestronglyMeasurable

theorem J_lp (ht : 0 < θ) (hu : θ < 1) : MemLp (J θ) 2 (row k b) := by
  have hm : Measurable (fun z : (Fin b → Proj.Mark k) × Proj.Mark k ↦
      Moments.F (Proj.L θ) b z.2 z.1) :=
    Moments.F_meas _ _ (Proj.measurable_L θ) measurable_snd measurable_fst
  refine MemLp.of_bound hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun y ↦
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦
      Moments.norm_F _ _ (Proj.norm_L ht hu) x y)).trans (by simp)

theorem J_pin (ht : 0 < θ) (hu : θ < 1) (m : ℕ) (j : Fin b) :
    (∫ y, J θ y * G θ m (y j) ∂row k b) =
      -(1 / (b : ℝ)) * ∫ x, G θ b x * G θ m x ∂Proj.law k := by
  have e := Moments.H_pin (Proj.law k) (Proj.L θ) b (Proj.measurable_L θ)
    (Proj.norm_L ht hu) j (G_meas θ m) (G_bound ht hu m)
  have ev (u : Proj.Mark k) : (∫ x, Proj.L θ x u *
      (Moments.g (Proj.law k) (Proj.L θ) x) ^ (b-1) ∂Proj.law k) * G θ m u =
      mu k θ b * G θ m u - (1 / (b : ℝ)) * (G θ b u * G θ m u) := by
    simp only [Moments.g, Proj.L_integral]
    have hs := Proj.single_projection ht hu (Fin.pos j) u
    unfold kernel at hs
    rw [sub_eq_iff_eq_add.mp hs]
    unfold G
    ring
  simp_rw [ev] at e
  have h (d : ℕ) : MemLp (G θ d) 2 (Proj.law k) := G_lp ht hu d measurable_id
  have hprod : Integrable (fun x ↦ G θ b x * G θ m x) (Proj.law k) := (h b).integrable_mul (h m)
  rw [integral_sub (((h m).integrable (by norm_num)).const_mul _)
    (hprod.const_mul _), integral_const_mul, integral_const_mul,
    G_mean ht, mul_zero, zero_sub, ← neg_mul] at e
  exact e

theorem shore_avg_Y (ht : 0 < θ) (hu : θ < 1) (x : Fin a → Proj.Mark k) (b : ℕ) :
    (∫ y, shore θ x y ∂row k b) = GS θ b x + (a : ℝ) * mu k θ b := by
  unfold shore
  have h (i : Fin a) : Integrable (fun y ↦ Moments.F (Proj.L θ) b (x i) y) (row k b) :=
    (F_lp ht hu measurable_const measurable_id).integrable (by norm_num)
  rw [integral_finsetSum _ (fun i _ ↦ h i)]
  simp only [Proj.F_expect, GS, G, centered, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_add_cancel]

theorem shore_avg_X (ht : 0 < θ) (hu : θ < 1) (a : ℕ) (y : Fin b → Proj.Mark k) :
    (∫ x, shore θ x y ∂row k a) = (a : ℝ) * J θ y := by
  have hg : Measurable (fun x ↦ Moments.F (Proj.L θ) b x y) :=
    Moments.F_meas _ _ (Proj.measurable_L θ) measurable_id measurable_const
  unfold shore
  have h (i : Fin a) : Integrable (fun x ↦ Moments.F (Proj.L θ) b (x i) y) (row k a) :=
    (F_lp ht hu (measurable_pi_apply i) measurable_const).integrable (by norm_num)
  rw [integral_finsetSum _ (fun i _ ↦ h i)]
  have hi (i : Fin a) : (∫ x, Moments.F (Proj.L θ) b (x i) y ∂row k a) = J θ y :=
    integral_comp_eval (μ := fun _ : Fin a ↦ Proj.law k) (i := i) hg.aestronglyMeasurable
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem R_avg_Y (ht : 0 < θ) (hu : θ < 1) (x : Fin a → Proj.Mark k) (b : ℕ) :
    (∫ y, R θ (x,y) ∂row k b) = 0 := by
  have hs : Integrable (fun y ↦ shore θ x y) (row k b) :=
    (shore_lp ht hu measurable_const measurable_id).integrable (by norm_num)
  have hg : Integrable (fun y ↦ GS θ b y) (row k b) :=
    (GS_lp ht hu b measurable_id).integrable (by norm_num)
  change (∫ y, shore θ x y - (a : ℝ) * mu k θ b -
    (GS θ b x - ((a : ℝ)/b) * GS θ b y) ∂row k b) = 0
  rw [integral_sub, integral_sub hs (integrable_const _),
    integral_sub (integrable_const _) (hg.const_mul _), integral_const_mul ((a : ℝ) / b), GS_mean ht hu,
    shore_avg_Y ht hu]
  · simp
  · exact hs.sub (integrable_const _)
  · exact (integrable_const _).sub (hg.const_mul _)

theorem R_avg_X (ht : 0 < θ) (hu : θ < 1) (a : ℕ) (y : Fin b → Proj.Mark k) :
    (∫ x, R θ (x,y) ∂row k a) =
      (a : ℝ) * J θ y - a * mu k θ b + ((a : ℝ)/b) * GS θ b y := by
  have hs : Integrable (fun x ↦ shore θ x y) (row k a) :=
    (shore_lp ht hu measurable_id measurable_const).integrable (by norm_num)
  have hg : Integrable (fun x ↦ GS θ b x) (row k a) :=
    (GS_lp ht hu b measurable_id).integrable (by norm_num)
  change (∫ x, shore θ x y - (a : ℝ) * mu k θ b -
    (GS θ b x - ((a : ℝ)/b) * GS θ b y) ∂row k a) = _
  rw [integral_sub, integral_sub hs (integrable_const _), integral_sub hg (integrable_const _),
    GS_mean ht hu, shore_avg_X ht hu]
  · simp
  · exact hs.sub (integrable_const _)
  · exact hg.sub (integrable_const _)

theorem R_first (ht : 0 < θ) (hu : θ < 1) (i : Fin a) (b m : ℕ) :
    (∫ ω, R θ ω * G θ m (ω.1 i) ∂pairLaw a b k) = 0 := by
  have h : Integrable (fun ω ↦ R θ ω * G θ m (ω.1 i)) (pairLaw a b k) :=
    (R_lp ht hu measurable_fst measurable_snd).integrable_mul
      (G_lp ht hu m ((measurable_pi_apply i).comp measurable_fst))
  unfold pairLaw at h ⊢
  rw [integral_prod _ h]
  simp only [integral_mul_const, R_avg_Y ht hu, zero_mul, integral_zero]

theorem R_second (ht : 0 < θ) (hu : θ < 1) (a : ℕ) (j : Fin b) (m : ℕ) :
    (∫ ω, R θ ω * G θ m (ω.2 j) ∂pairLaw a b k) = 0 := by
  have h : Integrable (fun ω ↦ R θ ω * G θ m (ω.2 j)) (pairLaw a b k) :=
    (R_lp ht hu measurable_fst measurable_snd).integrable_mul
      (G_lp ht hu m ((measurable_pi_apply j).comp measurable_snd))
  unfold pairLaw at h ⊢
  rw [integral_prod_symm _ h]
  simp only [integral_mul_const, R_avg_X ht hu, add_mul, sub_mul, mul_assoc]
  have hx : MemLp (fun y ↦ G θ m (y j)) 2 (row k b) := G_lp ht hu m (measurable_pi_apply j)
  have hj : Integrable (fun y ↦ J θ y * G θ m (y j)) (row k b) := (J_lp ht hu).integrable_mul hx
  have hs : Integrable (fun y ↦ GS θ b y * G θ m (y j)) (row k b) :=
    (GS_lp ht hu b measurable_id).integrable_mul hx
  rw [integral_add, integral_sub]
  · simp only [integral_const_mul, J_pin ht hu, GS_pin ht hu, G_row_mean ht]
    ring
  · exact hj.const_mul _
  · exact ((hx.integrable (by norm_num)).const_mul _).const_mul _
  · exact (hj.const_mul _).sub (((hx.integrable (by norm_num)).const_mul _).const_mul _)
  · exact hs.const_mul _

theorem R_GS_first (ht : 0 < θ) (hu : θ < 1) (a b m : ℕ) :
    (∫ ω, R θ ω * GS θ m ω.1 ∂pairLaw a b k) = 0 := by
  simp only [GS, Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ ↦ R_first ht hu i b m
  · intro i _
    exact (R_lp ht hu measurable_fst measurable_snd).integrable_mul
      (G_lp ht hu m ((measurable_pi_apply i).comp measurable_fst))

theorem R_GS_second (ht : 0 < θ) (hu : θ < 1) (a b m : ℕ) :
    (∫ ω, R θ ω * GS θ m ω.2 ∂pairLaw a b k) = 0 := by
  simp only [GS, Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun j _ ↦ R_second ht hu a j m
  · intro j _
    exact (R_lp ht hu measurable_fst measurable_snd).integrable_mul
      (G_lp ht hu m ((measurable_pi_apply j).comp measurable_snd))

theorem shore_mean (ht : 0 < θ) (hu : θ < 1) (a b : ℕ) :
    (∫ ω, shore θ ω.1 ω.2 ∂pairLaw a b k) = (a : ℝ) * mu k θ b := by
  have hi : Integrable (fun ω ↦ shore θ ω.1 ω.2) (pairLaw a b k) :=
    (shore_lp ht hu measurable_fst measurable_snd).integrable (by norm_num)
  unfold pairLaw at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [shore_avg_Y ht hu]
  have hg : Integrable (fun x ↦ GS θ b x) (row k a) :=
    (GS_lp ht hu b measurable_id).integrable (by norm_num)
  rw [integral_add hg (integrable_const _), GS_mean ht hu]
  simp

theorem total_mean (ht : 0 < θ) (hu : θ < 1) (a b : ℕ) :
    (∫ ω, total θ ω ∂pairLaw a b k) = Asym.mean k a b θ := by
  unfold total Asym.mean
  rw [integral_add, shore_mean ht hu]
  · exact congrArg (_ + ·) ((integral_prod_swap (μ := row k b) (ν := row k a)
      (fun z ↦ shore θ z.1 z.2)).trans (shore_mean ht hu b a))
  · exact (shore_lp ht hu measurable_fst measurable_snd).integrable (by norm_num)
  · exact (shore_lp ht hu measurable_snd measurable_fst).integrable (by norm_num)

theorem total_lp (ht : 0 < θ) (hu : θ < 1) (a b : ℕ) : MemLp (total θ) 2 (pairLaw a b k) :=
  (shore_lp ht hu measurable_fst measurable_snd).add (shore_lp ht hu measurable_snd measurable_fst)

theorem bothProj_lp (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) (hb : 0 < b) :
    MemLp (bothProj θ) 2 (pairLaw a b k) := by
  have h : bothProj θ = fun ω : Pair a b k ↦ ∑ i, X θ i ω :=
    funext fun ω ↦ (X_sum θ ha hb ω).symm
  rw [h]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (Input.memLp_Z (NeZero.pos k) ht hu i).comp_measurePreserving times_preserving

theorem bothProj_mean (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) (hb : 0 < b) :
    (∫ ω, bothProj θ ω ∂pairLaw a b k) = 0 := by
  have h : bothProj θ = fun ω : Pair a b k ↦ ∑ i, X θ i ω :=
    funext fun ω ↦ (X_sum θ ha hb ω).symm
  rw [h, integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ ↦ X_mean ht i
  · intro i _
    exact ((Input.memLp_Z (NeZero.pos k) ht hu i).comp_measurePreserving
      times_preserving).integrable (by norm_num)

#eval Lean.versionString
#print axioms row
#print axioms G
#print axioms GS
#print axioms R
#print axioms J
#print axioms G_meas
#print axioms G_bound
#print axioms G_mean
#print axioms G_lp
#print axioms GS_lp
#print axioms F_lp
#print axioms shore_lp
#print axioms R_lp
#print axioms G_row_mean
#print axioms GS_mean
#print axioms GS_pin
#print axioms J_lp
#print axioms J_pin
#print axioms shore_avg_Y
#print axioms shore_avg_X
#print axioms R_avg_Y
#print axioms R_avg_X
#print axioms R_first
#print axioms R_second
#print axioms R_GS_first
#print axioms R_GS_second
#print axioms shore_mean
#print axioms total_mean
#print axioms total_lp
#print axioms bothProj_lp
#print axioms bothProj_mean
end Peaks281.MarkBridge
