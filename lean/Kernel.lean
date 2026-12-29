import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic bounds underlying (6)–(8) for the common-input calculation. -/

namespace Peaks281.Kernel

/-- Remainder of the linearization of the power of degree n+1, including degree one. -/
noncomputable def rem (n : ℕ) (w v : ℝ) : ℝ :=
  w ^ (n + 1) - v ^ (n + 1) - (n + 1 : ℝ) * (w - v) * v ^ n

/-- Multiplying by w leaves just a square increment, even when w is below v. -/
theorem rem_step (n : ℕ) (w v : ℝ) :
    rem (n + 1) w v = w * rem n w v + (n + 1 : ℝ) * (w - v) ^ 2 * v ^ n := by
  simp only [rem, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- Degree n+2. The coefficient is exactly (n+2 choose 2). -/
theorem rem_bound {w v M E : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (hwM : w ≤ M)
    (hvM : v ≤ M) (he : |w - v| ≤ E) (n : ℕ) :
    0 ≤ rem (n + 1) w v ∧
    rem (n + 1) w v ≤ ((n : ℝ) + 2) * (n + 1) / 2 * E ^ 2 * M ^ n := by
  have hm := hw.trans hwM
  have hs := sq_le_sq.mpr (he.trans (le_abs_self E))
  induction n with
  | zero =>
    rw [show rem (0 + 1) w v = (w - v) ^ 2 by simp [rem]; ring]
    exact ⟨sq_nonneg _, by simpa using hs⟩
  | succ n ih =>
    rw [rem_step (n + 1), Nat.cast_succ]
    refine ⟨add_nonneg (mul_nonneg hw ih.1) (by positivity), ?_⟩
    calc
      _ ≤ M * (((n : ℝ) + 2) * (n + 1) / 2 * E ^ 2 * M ^ n) +
          (n + 1 + 1 : ℝ) * E ^ 2 * M ^ (n + 1) :=
        add_le_add (mul_le_mul hwM ih.2 ih.1 hm)
          (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
            (pow_le_pow_left₀ hv hvM _) (by positivity) (by positivity))
      _ = _ := by ring

/-- Pointwise majorant in (8), after the common marginal and covariance bounds. -/
theorem shared_majorant (n : ℕ) {w v δ θ k t s : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hwM : w ≤ 1 - δ * max t s) (hvM : v ≤ 1 - δ * max t s)
    (he : |w - v| ≤ θ ^ 2 * min t s / k) :
    0 ≤ rem (n + 1) w v ∧
    rem (n + 1) w v ≤ ((n : ℝ) + 2) * (n + 1) / 2 * (θ ^ 4 / k ^ 2) *
      min t s ^ 2 * (1 - δ * max t s) ^ n :=
  ⟨(rem_bound hw hv hwM hvM he n).1, (rem_bound hw hv hwM hvM he n).2.trans_eq (by ring)⟩

/-- The b=1 contribution to (7) vanishes identically. -/
theorem rem_zero (w v : ℝ) : rem 0 w v = 0 := by simp [rem]

/-- The first-order estimate in (6) for b=n+1. -/
theorem first_majorant (n : ℕ) {u v M E : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u)
    (hum : u ≤ M) (he : u - v ≤ E) :
    u ^ (n + 1) - v ^ (n + 1) ≤ E * (n + 1 : ℝ) * M ^ n := by
  have hu := hv.trans hvu
  have h := abs_pow_sub_pow_le u v (n + 1)
  rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_of_nonneg hu, abs_of_nonneg hv,
    max_eq_left hvu, Nat.cast_succ, Nat.add_sub_cancel] at h
  exact ((le_abs_self _).trans h).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity))
      (pow_le_pow_left₀ hu hum _) (by positivity)
        (mul_nonneg ((sub_nonneg.mpr hvu).trans he) (by positivity)))

/-- The beta integral on the original unit interval, with scaling δ. -/
noncomputable def moment (δ : ℝ) (m n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ m * (1 - δ * t) ^ n

/-- Integration by parts retaining the finite endpoint term. -/
theorem moment_identity (δ : ℝ) (m n : ℕ) :
    (m : ℝ) * moment δ (m - 1) (n + 1) - ((n : ℝ) + 1) * δ * moment δ m n =
      (1 - δ) ^ (n + 1) - (0 : ℝ) ^ m := by
  let F := fun t : ℝ ↦ t ^ m * (1 - δ * t) ^ (n + 1)
  let U := fun t : ℝ ↦ (m : ℝ) * (t ^ (m - 1) * (1 - δ * t) ^ (n + 1))
  let V := fun t : ℝ ↦ ((n : ℝ) + 1) * δ * (t ^ m * (1 - δ * t) ^ n)
  have hu : Continuous U := by unfold U; fun_prop
  have hv : Continuous V := by unfold V; fun_prop
  have der (x : ℝ) : HasDerivAt F (U x - V x) x := by
    have h₁ := (hasDerivAt_id' x).pow m
    have h₂ := (((hasDerivAt_id' x).const_mul δ).const_sub 1).pow (n + 1)
    refine (h₁.mul h₂).congr_deriv ?_
    simp only [U, V, Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel]
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun t ↦ U t - V t) (a := 0) (b := 1)
    (fun x _ ↦ der x) ((hu.sub hv).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hu.intervalIntegrable 0 1)
    (hv.intervalIntegrable 0 1)] at eq
  unfold U V F at eq
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at eq
  simpa only [one_pow, one_mul, mul_one, mul_zero, sub_zero, moment] using eq

/-- Bound at the constant moment. -/
theorem moment_base {δ : ℝ} (hd : δ ≤ 1) (n : ℕ) :
    ((n : ℝ) + 1) * δ * moment δ 0 n ≤ 1 := by
  have h := moment_identity δ 0 n
  simp only [Nat.cast_zero, zero_mul, zero_sub, pow_zero] at h
  linarith only [h, pow_nonneg (sub_nonneg.mpr hd) (n + 1)]

/-- Positive left degree gives a nonnegative boundary loss in the recurrence. -/
theorem moment_step {δ : ℝ} (hd : δ ≤ 1) (m n : ℕ) :
    ((n : ℝ) + 1) * δ * moment δ (m + 1) n ≤ ((m : ℝ) + 1) * moment δ m (n + 1) := by
  have h := moment_identity δ (m + 1) n
  rw [Nat.cast_succ, Nat.add_sub_cancel, zero_pow (Nat.succ_ne_zero _), sub_zero] at h
  exact sub_nonneg.mp (h.symm ▸ pow_nonneg (sub_nonneg.mpr hd) (n + 1) :
    0 ≤ ((m : ℝ) + 1) * moment δ m (n + 1) - ((n : ℝ) + 1) * δ * moment δ (m + 1) n)

/-- Recurrence as a monotone transformation of an upper bound. -/
theorem lift_moment {δ B : ℝ} (hp : 0 < δ) (hd : δ ≤ 1) (m n : ℕ)
    (h : moment δ m (n + 1) ≤ B) :
    moment δ (m + 1) n ≤ ((m : ℝ) + 1) * B / (((n : ℝ) + 1) * δ) :=
  (le_div_iff₀' (by positivity)).mpr ((moment_step hd m n).trans
    (mul_le_mul_of_nonneg_left h (by positivity)))

/-- The linear moment in (6), with b=n+1. -/
theorem moment_one {δ : ℝ} (hp : 0 < δ) (hd : δ ≤ 1) (n : ℕ) :
    moment δ 1 n ≤ 1 / (δ ^ 2 * ((n : ℝ) + 1) * (n + 2)) := by
  have h := lift_moment hp hd 0 n
    ((le_div_iff₀' (by positivity)).mpr (moment_base hd (n + 1)))
  refine h.trans_eq ?_
  push_cast
  field_simp
  ring

/-- The cubic moment in (8), with b=n+2. -/
theorem moment_three {δ : ℝ} (hp : 0 < δ) (hd : δ ≤ 1) (n : ℕ) :
    moment δ 3 n ≤ 6 / (δ ^ 4 * ((n : ℝ) + 1) * (n + 2) * (n + 3) * (n + 4)) := by
  have h := lift_moment hp hd 2 n
    (lift_moment hp hd 1 (n + 1) (moment_one hp hd (n + 1 + 1)))
  refine h.trans_eq ?_
  push_cast
  field_simp
  ring

/-- Right side of (6) with its full prefactor. -/
theorem eq_six_bound (n : ℕ) {θ k : ℝ} (hp : 0 < θ) (hk : 0 < k) (hθ : θ ≤ k) :
    ((n : ℝ) + 1) * θ ^ 2 / k * moment (θ / k) 1 n ≤ k / (n + 2) := by
  have h := moment_one (div_pos hp hk) ((div_le_one hk).mpr hθ) n
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ ((n : ℝ) + 1) * θ ^ 2 / k)).trans_eq ?_
  field_simp

/-- Right side of (8) with the two triangular regions' factor 2/3. -/
theorem eq_eight_bound (n : ℕ) {θ k : ℝ} (hp : 0 < θ) (hk : 0 < k) (hθ : θ ≤ k) :
    ((n : ℝ) + 2) * (n + 1) / 2 * (θ ^ 4 / k ^ 2) * (2 / 3) * moment (θ / k) 3 n ≤
      2 * k ^ 2 / ((n + 3) * (n + 4)) := by
  have h := moment_three (div_pos hp hk) ((div_le_one hk).mpr hθ) n
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ ((n : ℝ) + 2) * (n + 1) / 2 * (θ ^ 4 / k ^ 2) * (2 / 3))).trans_eq ?_
  field_simp
  ring

/-- Specialization of the pointwise first-order estimate to the two one-edge moments. -/
theorem edge_majorant (n : ℕ) {θ k t : ℝ} (hp : 0 < θ) (hθ : θ ≤ 1) (hk : 1 ≤ k)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - (2 * θ - θ ^ 2) * t / k) ^ (n + 1) - ((1 - θ / k * t) ^ 2) ^ (n + 1) ≤
      ((n : ℝ) + 1) * θ ^ 2 / k * (t ^ 1 * (1 - θ / k * t) ^ n) := by
  have hk' : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hx : 0 ≤ t / k := div_nonneg ht.1 hk'.le
  have hx' := (div_le_one hk').mpr (ht.2.trans hk)
  have eq : 1 - (2 * θ - θ ^ 2) * t / k - (1 - θ / k * t) ^ 2 =
      θ ^ 2 * (t / k) * (1 - t / k) := by ring
  have hd : 0 ≤ 1 - t / k := sub_nonneg.mpr hx'
  have hvu : (1 - θ / k * t) ^ 2 ≤ 1 - (2 * θ - θ ^ 2) * t / k :=
    sub_nonneg.mp (eq.symm ▸ mul_nonneg (mul_nonneg (sq_nonneg _) hx) hd)
  have hum : 1 - (2 * θ - θ ^ 2) * t / k ≤ 1 - θ / k * t := by
    apply sub_nonneg.mp
    exact (show 1 - θ / k * t - (1 - (2 * θ - θ ^ 2) * t / k) =
      θ * (1 - θ) * (t / k) by ring).symm ▸ mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hθ)) hx
  have he : 1 - (2 * θ - θ ^ 2) * t / k - (1 - θ / k * t) ^ 2 ≤ θ ^ 2 * (t / k) :=
    eq.trans_le (mul_le_of_le_one_right (by positivity) (sub_le_self _ hx))
  exact (first_majorant n (sq_nonneg _) hvu hum he).trans_eq (by ring)

/-- Full deterministic unit-interval estimate in (6), without an integrability assumption. -/
theorem edge_integral (n : ℕ) {θ k : ℝ} (hp : 0 < θ) (hθ : θ ≤ 1) (hk : 1 ≤ k) :
    (∫ t in (0 : ℝ)..1, (1 - (2 * θ - θ ^ 2) * t / k) ^ (n + 1) -
       ((1 - θ / k * t) ^ 2) ^ (n + 1)) ≤ k / (n + 2) := by
  have h := eq_six_bound n hp (zero_lt_one.trans_le hk) (hθ.trans hk)
  unfold moment at h
  rw [← intervalIntegral.integral_const_mul] at h
  exact (intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun _ ht ↦ edge_majorant n hp hθ hk ht)).trans h

/-- Elementary inner moment giving the factor 1/3 on one triangle. -/
theorem triangle_inner (s : ℝ) : (∫ t in (0 : ℝ)..s, t ^ 2) = s ^ 3 / 3 := by
  have der (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
    refine (((hasDerivAt_id' x).pow 3).div_const 3).congr_deriv ?_
    norm_num
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t ^ 3 / 3) (f' := fun t ↦ t ^ 2) (a := 0) (b := s)
    (fun x _ ↦ der x) (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- Both triangular copies of the deterministic majorant, with the sharp coefficient. -/
theorem triangles_integral (n : ℕ) {θ k : ℝ} (hp : 0 < θ) (hk : 0 < k) (hθ : θ ≤ k) :
    2 * (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
      ((n : ℝ) + 2) * (n + 1) / 2 * (θ ^ 4 / k ^ 2) * t ^ 2 * (1 - θ / k * s) ^ n) ≤
      2 * k ^ 2 / ((n + 3) * (n + 4)) := by
  let A := ((n : ℝ) + 2) * (n + 1) / 2 * (θ ^ 4 / k ^ 2)
  have inner (s : ℝ) :
      (∫ t in (0 : ℝ)..s, A * t ^ 2 * (1 - θ / k * s) ^ n) =
      A / 3 * (s ^ 3 * (1 - θ / k * s) ^ n) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, triangle_inner]
    ring
  change 2 * (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
    A * t ^ 2 * (1 - θ / k * s) ^ n) ≤ _
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul]
  refine le_trans (le_of_eq ?_) (eq_eight_bound n hp hk hθ)
  unfold A moment
  ring

#eval Lean.versionString
#print axioms rem
#print axioms rem_step
#print axioms rem_bound
#print axioms shared_majorant
#print axioms rem_zero
#print axioms first_majorant
#print axioms moment
#print axioms moment_identity
#print axioms moment_base
#print axioms moment_step
#print axioms lift_moment
#print axioms moment_one
#print axioms moment_three
#print axioms eq_six_bound
#print axioms eq_eight_bound
#print axioms edge_majorant
#print axioms edge_integral
#print axioms triangle_inner
#print axioms triangles_integral

end Peaks281.Kernel
