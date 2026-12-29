import Triangle
import Center
import MarkMoments

open MeasureTheory Peaks281.Asym
noncomputable section
namespace Peaks281.Proj
variable {k b : ℕ} [NeZero k] {θ : ℝ}

def liftOne (k b : ℕ) [NeZero k] (θ : ℝ) (y : Mark k) :=
  (∫ x, weighted θ (b-1) x y ∂law k) - mu k θ b

theorem lift_meas (k b : ℕ) [NeZero k] (θ : ℝ) :
    Measurable (liftOne k b θ) :=
  ((partial_meas θ (b-1)).stronglyMeasurable.integral_prod_left
    (μ := law k)).measurable.sub measurable_const

theorem lift_eq (ht : 0 < θ) (hu : θ < 1) (hb : 0 < b) (y : Mark k) :
    liftOne k b θ y = -centered k θ b y.1 / b := single_projection ht hu hb y

theorem lift_zero (ht : 0 < θ) (hu : θ < 1) (hb : 0 < b) :
    (∫ y, liftOne k b θ y ∂law k) = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hi : Integrable (Function.uncurry (weighted θ m)) ((law k).prod (law k)) :=
    bounded_int (partial_meas θ m) (fun z ↦ partial_bounds ht hu m z.1 z.2)
  unfold liftOne
  have hi2 : Integrable (fun y ↦ ∫ x, weighted θ m x y ∂law k) (law k) := hi.integral_prod_right
  change (∫ y, (∫ x, weighted θ m x y ∂law k) - mu k θ (m+1) ∂law k) = 0
  rw [integral_sub hi2 (integrable_const _),
      weighted_expectation ht hu, integral_const, probReal_univ, one_smul, sub_self]

theorem lift_norm (ht : 0 < θ) (hu : θ < 1) (hb : 0 < b) (y : Mark k) :
    ‖liftOne k b θ y‖ ≤ 1 := by
  rw [lift_eq ht hu hb, norm_div, norm_neg]
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h := kernel_base hk ht hu y.1.property.1 y.1.property.2
  have hm : 0 ≤ mu k θ b ∧ mu k θ b ≤ 1 := by
    rw [← H_expect b ht hu]
    have hl (u : Fin b → Mark k) :
        0 ≤ Moments.H (law k) (L θ) b u ∧ Moments.H (law k) (L θ) b u ≤ 1 := by
      constructor
      · exact integral_nonneg fun x ↦ Finset.prod_nonneg (fun j _ ↦ (L_bounds ht hu x (u j)).1)
      · apply le_trans (le_abs_self _)
        exact (norm_integral_le_of_norm_le_const
          (ae_of_all _ (fun x ↦ Moments.norm_F (L θ) b (norm_L ht hu) x u))).trans (by simp)
    exact ⟨integral_nonneg (fun u ↦ (hl u).1),
      by
        simpa using integral_mono_of_nonneg (μ := Moments.row (law k) b)
          (ae_of_all _ (fun u ↦ (hl u).1)) (integrable_const (1:ℝ))
          (ae_of_all _ (fun u ↦ (hl u).2))⟩
  have hp : 0 ≤ kernel k θ b y.1 := pow_nonneg h.1 _
  have hp' : kernel k θ b y.1 ≤ 1 := pow_le_one₀ h.1 h.2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg b)]
  exact div_le_one_of_le₀ ((show ‖centered k θ b y.1‖ ≤ 1 by
    rw [Real.norm_eq_abs,centered,abs_le]; constructor <;> linarith).trans
      (by exact_mod_cast hb)) (by positivity)

theorem H_lp (ht : 0 < θ) (hu : θ < 1) :
    MemLp (Moments.H (law k) (L θ) b) 2 (Moments.row (law k) b) := by
  have hm : Measurable (Function.uncurry (Moments.F (L (k := k) θ) b)) :=
    Moments.F_meas _ b (measurable_L θ) measurable_fst measurable_snd
  apply MemLp.of_bound hm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable 1
  exact ae_of_all _ fun y ↦ (norm_integral_le_of_norm_le_const
    (ae_of_all (law k) fun x ↦ Moments.norm_F (L θ) b (norm_L ht hu) x y)).trans (by simp)

theorem lift_lp (ht : 0 < θ) (hu : θ < 1) (hb : 0 < b) :
    MemLp (liftOne k b θ) 2 (law k) :=
  MemLp.of_bound (lift_meas k b θ).aestronglyMeasurable 1
    (ae_of_all _ (lift_norm ht hu hb))

def remH (k b : ℕ) [NeZero k] (θ : ℝ) (y : Fin b → Mark k) : ℝ :=
  Moments.H (law k) (L θ) b y - mu k θ b - Moments.total b (liftOne k b θ) y

theorem H_residual (ht : 0 < θ) (hu : θ < 1) (hb : 0 < b) :
    (∫ y, remH k b θ y ^ 2 ∂Moments.row (law k) b) ≤
    2 * (k : ℝ)^2 / (((b:ℝ) + 1) * (b + 2)) := by
  have hpin (j : Fin b) :
      (∫ y, Moments.H (law k) (L θ) b y * liftOne k b θ (y j)
        ∂Moments.row (law k) b) = ∫ x, liftOne k b θ x ^2 ∂law k := by
    rw [Moments.H_pin _ _ _ (measurable_L θ) (norm_L ht hu) j
      (lift_meas _ _ _) (lift_norm ht hu hb)]
    have eq (y : Mark k) :
        (∫ x, L θ x y * Moments.g (law k) (L θ) x ^ (b-1) ∂law k) * liftOne k b θ y =
        liftOne k b θ y ^ 2 + mu k θ b * liftOne k b θ y := by
      simp only [Moments.g, L_integral, liftOne, weighted, kernel]
      ring
    simp_rw [eq]
    have hi := lift_lp (k:=k) ht hu hb
    rw [integral_add hi.integrable_sq ((hi.integrable (by norm_num)).const_mul _),
      integral_const_mul, lift_zero ht hu hb, mul_zero,add_zero]
  unfold remH
  rw [Moments.residual_square _ _ (H_lp ht hu) (lift_lp ht hu hb) (H_expect b ht hu)
    (lift_zero ht hu hb) hpin, H_two b ht hu]
  exact variance_residual_bound ht hu hb
end Peaks281.Proj
