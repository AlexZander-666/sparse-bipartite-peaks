import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Deterministic asymptotic estimates for the two-shore peak problem. -/
noncomputable section
open Filter Topology
namespace Peaks281.Asym

def mu (k : ℕ) (θ : ℝ) (m : ℕ) : ℝ :=
  (1 - (1 - θ / k) ^ (m + 1)) / ((θ / k) * (m + 1 : ℝ))

theorem tail_bound {k : ℕ} (hk : 0 < k) {θ : ℝ} (ht : θ < 1) (m : ℕ) :
    (1 - θ / k) ^ (m + 1) ≤ Real.exp (-(((m : ℝ) + 1) * θ / k)) :=
  have h : θ ≤ (k : ℝ) := ht.le.trans (Nat.one_le_cast.mpr hk)
  have hl : 0 ≤ 1 - θ / k := sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hk)).mpr h)
  have hu : 1 - θ / k ≤ Real.exp (-(θ / k)) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(θ / k))
  calc
    _ ≤ Real.exp (-(θ / k)) ^ (m + 1) := pow_le_pow_left₀ hl hu _
    _ = _ := by rw [← Real.exp_nat_mul, Nat.cast_add_one, mul_neg, mul_div_assoc]

theorem shifted {N : ℕ → ℝ} (hn : Tendsto N atTop atTop) {m : ℕ → ℕ} {c : ℝ}
    (hm : Tendsto (fun i ↦ (m i : ℝ) / N i) atTop (𝓝 c)) (x : ℝ) :
    Tendsto (fun i ↦ ((m i : ℝ) + x) / N i) atTop (𝓝 c) := by
  simpa only [← add_div, add_zero] using hm.add (hn.const_div_atTop x)

theorem scale {k : ℕ} (hk : 0 < k) {N : ℕ → ℝ} (hnp : ∀ i, 0 < N i)
    (hn : Tendsto N atTop atTop) {θ : ℕ → ℝ}
    (htp : ∀ i, 0 < θ i) (ht : ∀ i, θ i < 1)
    (hdiv : Tendsto (fun i ↦ N i * θ i) atTop atTop)
    {m : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun i ↦ (m i : ℝ) / N i) atTop (𝓝 c)) :
    Tendsto (fun i ↦ N i * θ i * mu k (θ i) (m i)) atTop (𝓝 (k / c : ℝ)) :=
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr := shifted hn hm 1
  have hbig : Tendsto (fun i ↦ ((m i : ℝ) + 1) * θ i / k) atTop atTop :=
    (Tendsto.pos_mul_atTop hc hr hdiv).atTop_div_const hk' |>.congr
      (fun i ↦ by have := hnp i; field_simp)
  have hexp : Tendsto (fun i ↦ Real.exp (-(((m i : ℝ) + 1) * θ i / k))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hbig)
  have htail : Tendsto (fun i ↦ (1 - θ i / k) ^ (m i + 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
      (fun i ↦ pow_nonneg (sub_nonneg.mpr ((div_le_one hk').mpr
        ((ht i).le.trans (Nat.one_le_cast.mpr hk)))) _)
      (fun i ↦ tail_bound hk (ht i) (m i))
  have h := (tendsto_const_nhds (x := (k : ℝ)) |>.div hr hc.ne').mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub htail)
  have h' : Tendsto (fun i ↦ N i * θ i * mu k (θ i) (m i)) atTop
      (𝓝 (k / c * (1 - 0) : ℝ)) :=
    h.congr (fun i ↦ by have := hnp i; have := htp i; dsimp [mu]; field_simp)
  by simpa only [sub_zero, mul_one] using h'

def num (a b : ℕ → ℕ) (i : ℕ) : ℝ := (a i : ℝ) + b i

structure Regime (k : ℕ) (a b : ℕ → ℕ) (p : ℕ → ℝ) (l : ℝ) : Prop where
  hk : 0 < k
  ha : ∀ i, 0 < a i
  hb : ∀ i, 0 < b i
  hp : ∀ i, 0 < p i
  hp1 : ∀ i, p i < 1
  hl : 0 < l
  hl1 : l < 1
  hn : Tendsto (num a b) atTop atTop
  hlarge : Tendsto (fun i ↦ num a b i * p i) atTop atTop
  hsmall : Tendsto p atTop (𝓝 0)
  hfrac : Tendsto (fun i ↦ (a i : ℝ) / num a b i) atTop (𝓝 l)

def star (x : ℝ) : ℝ := 2 * x - x ^ 2
def odds (l : ℝ) : ℝ := l / (1 - l)
def ratio (a b : ℕ → ℕ) (i : ℕ) : ℝ := (a i : ℝ) / b i
def mean (k a b : ℕ) (θ : ℝ) : ℝ := a * mu k θ b + b * mu k θ a
def edge (k : ℕ) (l : ℝ) : ℝ := k / 2 * (odds l + (odds l)⁻¹)
def diff (l : ℝ) : ℝ := odds l + (odds l)⁻¹ - 2
def input (k : ℕ) (l : ℝ) : ℝ := k / 2 * diff l * (diff l + 5)
def total (k : ℕ) (l : ℝ) : ℝ := k / 2 * (diff l ^ 2 + 6 * diff l + 2)

variable {k : ℕ} {a b : ℕ → ℕ} {p : ℕ → ℝ} {l : ℝ}

namespace Regime
theorem hnum (s : Regime k a b p l) (i : ℕ) : 0 < num a b i :=
  add_pos (Nat.cast_pos.mpr (s.ha i)) (Nat.cast_pos.mpr (s.hb i))

theorem hother (s : Regime k a b p l) :
    Tendsto (fun i ↦ (b i : ℝ) / num a b i) atTop (𝓝 (1 - l)) :=
  ((tendsto_const_nhds (x := (1 : ℝ))).sub s.hfrac).congr (fun i ↦ by
    have hn := s.hnum i
    rw [← div_self hn.ne', ← sub_div, show num a b i - a i = (b i : ℝ) from
      add_sub_cancel_left _ _])

theorem hratio (s : Regime k a b p l) : Tendsto (ratio a b) atTop (𝓝 (odds l)) :=
  (s.hfrac.div s.hother (sub_pos.mpr s.hl1).ne').congr (fun i ↦
    div_div_div_cancel_right₀ (s.hnum i).ne' _ _)

theorem hstar (s : Regime k a b p l) : Regime k a b (fun i ↦ star (p i)) l :=
  have hle : ∀ i, p i ≤ star (p i) := fun i ↦ by
    unfold star
    nlinarith [s.hp i, s.hp1 i]
  { s with
    hp := fun i ↦ (s.hp i).trans_le (hle i)
    hp1 := fun i ↦ by unfold star; nlinarith [sq_pos_of_pos (sub_pos.mpr (s.hp1 i))]
    hlarge := tendsto_atTop_mono
      (fun i ↦ mul_le_mul_of_nonneg_left (hle i) (s.hnum i).le) s.hlarge
    hsmall := by simpa [star] using (s.hsmall.const_mul 2).sub (s.hsmall.pow 2) }

theorem star_ratio (s : Regime k a b p l) :
    Tendsto (fun i ↦ p i / star (p i)) atTop (𝓝 (1 / 2 : ℝ)) :=
  have hd : Tendsto (fun i ↦ 2 - p i) atTop (𝓝 (2 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub s.hsmall
  ((tendsto_const_nhds (x := (1 : ℝ))).div hd (by norm_num)).congr (fun i ↦ by
    rw [show star (p i) = p i * (2 - p i) by unfold star; ring,
      ← div_div, div_self (s.hp i).ne']; rfl)

theorem scaled (s : Regime k a b p l)
    {m : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun i ↦ (m i : ℝ) / num a b i) atTop (𝓝 c)) :
    Tendsto (fun i ↦ num a b i * p i * mu k (p i) (m i)) atTop (𝓝 (k / c : ℝ)) :=
  scale s.hk s.hnum s.hn s.hp s.hp1 s.hlarge hc hm

theorem mean_limit (s : Regime k a b p l) :
    Tendsto (fun i ↦ p i * mean k (a i) (b i) (p i)) atTop
      (𝓝 (k * (odds l + (odds l)⁻¹) : ℝ)) :=
  have h := (s.hfrac.mul (s.scaled (sub_pos.mpr s.hl1) s.hother)).add
    (s.hother.mul (s.scaled s.hl s.hfrac))
  have heq : l * (k / (1-l)) + (1-l) * (k / l) = (k : ℝ) * (odds l + (odds l)⁻¹) := by
    rw [odds, inv_div]; ring
  heq ▸ h.congr (fun i ↦ by have := s.hnum i; dsimp [mean]; field_simp)

theorem edge_limit (s : Regime k a b p l) :
    Tendsto (fun i ↦ p i * (mean k (a i) (b i) (p i) -
      mean k (a i) (b i) (star (p i)))) atTop (𝓝 (edge k l)) :=
  have h := s.mean_limit.sub (s.star_ratio.mul s.hstar.mean_limit)
  have heq : (k : ℝ) * (odds l + (odds l)⁻¹) -
      1 / 2 * (k * (odds l + (odds l)⁻¹)) = edge k l := by unfold edge; ring
  heq ▸ h.congr (fun i ↦ by have := s.hstar.hp i; field_simp)

theorem htwo (s : Regime k a b p l) {m : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun i ↦ (m i : ℝ) / num a b i) atTop (𝓝 c)) :
    Tendsto (fun i ↦ num a b i * p i * mu k (p i) (2 * m i)) atTop
      (𝓝 (k / (2 * c) : ℝ)) :=
  s.scaled (mul_pos (by norm_num : (0 : ℝ) < 2) hc)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hm.const_mul 2)

theorem hsum (s : Regime k a b p l) :
    Tendsto (fun i ↦ num a b i * p i * mu k (p i) (a i + b i)) atTop (𝓝 (k : ℝ)) :=
  have ht : Tendsto (fun i ↦ ((a i + b i : ℕ) : ℝ) / num a b i) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr (fun i ↦ by rw [Nat.cast_add]; exact (div_self (s.hnum i).ne').symm)
  by simpa only [div_one] using s.scaled zero_lt_one ht

theorem hinv (s : Regime k a b p l) :
    Tendsto (fun i ↦ (ratio a b i)⁻¹) atTop (𝓝 (odds l)⁻¹) :=
  s.hratio.inv₀ (div_pos s.hl (sub_pos.mpr s.hl1)).ne'

theorem hcentering (s : Regime k a b p l) :
    Tendsto (fun i ↦ num a b i * p i *
      (mu k (p i) (b i) - (ratio a b i)⁻¹ * mu k (p i) (a i)) ^ 2) atTop (𝓝 0) :=
  have h := (s.scaled (sub_pos.mpr s.hl1) s.hother).sub
    (s.hinv.mul (s.scaled s.hl s.hfrac))
  ((h.pow 2).div_atTop s.hlarge).congr (fun i ↦ by
    have hn := s.hnum i
    have hp := s.hp i
    field_simp)

end Regime

def projection (k a b : ℕ) (θ : ℝ) : ℝ :=
  let r := (a : ℝ) / b
  ((a : ℝ) + b) * r * (mu k θ (2 * b) - 2 * r⁻¹ * mu k θ (a+b) +
    (r⁻¹)^2 * mu k θ (2 * a) - (mu k θ b - r⁻¹ * mu k θ a)^2)

theorem input_identity (k : ℕ) (hl : 0 < l) (hl1 : l < 1) :
    odds l * (k / (2 * (1-l)) - 2 * (odds l)⁻¹ * k +
      ((odds l)⁻¹)^2 * (k / (2 * l)) - 0) = input k l := by
  have hl' := sub_pos.mpr hl1
  unfold input diff odds
  field_simp
  ring

theorem Regime.projection_limit (s : Regime k a b p l) :
    Tendsto (fun i ↦ p i * projection k (a i) (b i) (p i)) atTop (𝓝 (input k l)) :=
  have h := s.hratio.mul
    ((((s.htwo (sub_pos.mpr s.hl1) s.hother).sub ((s.hinv.const_mul 2).mul s.hsum)).add
      ((s.hinv.pow 2).mul (s.htwo s.hl s.hfrac))).sub s.hcentering)
  (input_identity k s.hl s.hl1) ▸ h.congr (fun i ↦ by dsimp [projection, ratio, num]; ring)

theorem diff_identity (hl : 0 < l) (hl1 : l < 1) :
    diff l = (2*l-1)^2 / (l*(1-l)) := by
  have hl' := sub_pos.mpr hl1
  unfold diff odds
  field_simp
  ring

theorem total_identity (k : ℕ) (l : ℝ) : edge k l + input k l = total k l := by
  unfold total input edge diff
  ring

theorem total_pos (hk : 0 < k) (hl : 0 < l) (hl1 : l < 1) : 0 < total k l :=
  have hd : 0 ≤ diff l := (diff_identity hl hl1).symm ▸
    div_nonneg (sq_nonneg (2*l-1)) (mul_pos hl (sub_pos.mpr hl1)).le
  by unfold total; positivity

def bound (k a b : ℕ) : ℝ :=
  (a : ℝ) * k / (b + 1 : ℝ) +
    2 * (a : ℝ) ^ 2 * (k : ℝ) ^ 2 / ((b + 1 : ℝ) * (b + 2 : ℝ))

theorem bound_limit {N : ℕ → ℝ} (hnp : ∀ i, 0 < N i) (hn : Tendsto N atTop atTop)
    {x y : ℝ} (hy : 0 < y)
    (ha : Tendsto (fun i ↦ (a i : ℝ) / N i) atTop (𝓝 x))
    (hb : Tendsto (fun i ↦ (b i : ℝ) / N i) atTop (𝓝 y)) (k : ℕ) :
    Tendsto (fun i ↦ bound k (a i) (b i)) atTop
      (𝓝 (x / y * k + 2 * (x / y) ^ 2 * (k : ℝ)^2)) :=
  have h1 := ha.div (shifted hn hb 1) hy.ne'
  have h2 := ha.div (shifted hn hb 2) hy.ne'
  have h := (h1.mul_const (k : ℝ)).add (((h1.mul h2).const_mul 2).mul_const ((k : ℝ)^2))
  have he := h.congr (f₂ := fun i ↦ bound k (a i) (b i))
    (fun i ↦ by have := hnp i; dsimp [bound]; field_simp)
  by simpa only [sq] using he

/-- The two-shore bound from (4) and (9). -/
def errBound (k a b : ℕ) : ℝ := 2 * (bound k a b + bound k b a)

theorem Regime.errBound_limit (s : Regime k a b p l) :
    Tendsto (fun i ↦ p i * errBound k (a i) (b i)) atTop (𝓝 0) :=
  have h := s.hsmall.mul (((bound_limit s.hnum s.hn (sub_pos.mpr s.hl1)
    s.hfrac s.hother k).add (bound_limit s.hnum s.hn s.hl s.hother s.hfrac k)).const_mul 2)
  by simpa only [zero_mul, errBound] using h

theorem Regime.remainder_limit (s : Regime k a b p l) {R : ℕ → ℝ}
    (hR : ∀ i, 0 ≤ R i) (hbound : ∀ i, R i ≤ errBound k (a i) (b i)) :
    Tendsto (fun i ↦ p i * R i) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s.errBound_limit
    (fun i ↦ mul_nonneg (s.hp i).le (hR i))
    (fun i ↦ mul_le_mul_of_nonneg_left (hbound i) (s.hp i).le)

/-- Equation (9) with its exact finite bounds supplies the hypotheses. -/
theorem Regime.conditionalMeanVariance_limit (s : Regime k a b p l) {V : ℕ → ℝ}
    (hlo : ∀ i, projection k (a i) (b i) (p i) ≤ V i)
    (hhi : ∀ i, V i ≤ projection k (a i) (b i) (p i) + errBound k (a i) (b i)) :
    Tendsto (fun i ↦ p i * V i) atTop (𝓝 (input k l)) :=
  have h := s.remainder_limit (R := fun i ↦ V i - projection k (a i) (b i) (p i))
    (fun i ↦ sub_nonneg.mpr (hlo i)) (fun i ↦ sub_le_iff_le_add'.mpr (hhi i))
  have hv := (s.projection_limit.add h).congr (f₂ := fun i ↦ p i * V i) (fun i ↦ by ring)
  by simpa only [add_zero] using hv

/-- Finite variance decomposition (15) and remainder bounds imply the full variance limit. -/
theorem Regime.variance_limit (s : Regime k a b p l) {R V : ℕ → ℝ}
    (hR : ∀ i, 0 ≤ R i) (hbound : ∀ i, R i ≤ errBound k (a i) (b i))
    (hvar : ∀ i, V i = (mean k (a i) (b i) (p i) - mean k (a i) (b i) (star (p i))) +
      projection k (a i) (b i) (p i) + R i) :
    Tendsto (fun i ↦ p i * V i) atTop (𝓝 (total k l)) :=
  have h := (s.edge_limit.add s.projection_limit).add (s.remainder_limit hR hbound)
  have hv := h.congr (f₂ := fun i ↦ p i * V i)
    (fun i ↦ by rw [hvar i, mul_add, mul_add])
  by simpa only [add_zero, total_identity] using hv

/-- Variance inequality (11), with the two scaled variance limits as inputs. -/
theorem Regime.concentration (s : Regime k a b p l) {V W D : ℕ → ℝ}
    (hv : Tendsto (fun i ↦ p i * V i) atTop (𝓝 (input k l)))
    (hw : Tendsto (fun i ↦ star (p i) * W i) atTop (𝓝 (input k l)))
    (hd : ∀ i, 0 ≤ D i) (hineq : ∀ i, D i ≤ 2 * p i ^ 2 * (V i + W i)) :
    Tendsto D atTop (𝓝 0) :=
  have h := (s.hsmall.const_mul 2).mul (hv.add (s.star_ratio.mul hw))
  have ht := h.congr (f₂ := fun i ↦ 2 * p i ^ 2 * (V i + W i))
    (fun i ↦ by have := s.hstar.hp i; field_simp)
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero, zero_mul] using ht) hd hineq

theorem Regime.edge_l2_limit (s : Regime k a b p l) {D : ℕ → ℝ}
    (hd : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun i ↦ D i + (p i * (mean k (a i) (b i) (p i) -
      mean k (a i) (b i) (star (p i))) - edge k l)^2) atTop (𝓝 0) := by
  simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
    hd.add ((s.edge_limit.sub (tendsto_const_nhds (x := edge k l))).pow 2)

def kernel (k : ℕ) (θ : ℝ) (m : ℕ) (x : ℝ) : ℝ := (1 - θ / k * x)^m
def centered (k : ℕ) (θ : ℝ) (m : ℕ) (x : ℝ) : ℝ := kernel k θ m x - mu k θ m

open intervalIntegral

theorem kernel_continuous (k : ℕ) (θ : ℝ) (m : ℕ) : Continuous (kernel k θ m) :=
  (continuous_const.sub (continuous_const.mul continuous_id)).pow m

theorem kernel_integral {θ : ℝ} (hk : 0 < k) (ht : 0 < θ) (m : ℕ) (x y : ℝ) :
    (∫ t in x..y, kernel k θ m t) =
      (kernel k θ (m+1) x - kernel k θ (m+1) y) / ((θ / k) * (m + 1 : ℝ)) := by
  unfold kernel
  rw [integral_comp_mul_left (fun u : ℝ ↦ (1-u)^m)
    (div_pos ht (Nat.cast_pos.mpr hk)).ne', integral_comp_sub_left (fun v : ℝ ↦ v^m) 1,
    integral_pow, smul_eq_mul]
  field_simp

theorem kernel_mu {θ : ℝ} (hk : 0 < k) (ht : 0 < θ) (m : ℕ) :
    (∫ t in (0 : ℝ)..1, kernel k θ m t) = mu k θ m := by
  rw [kernel_integral hk ht]
  simp only [kernel, mu, mul_zero, sub_zero, one_pow, mul_one]

theorem centered_product {θ : ℝ} (hk : 0 < k) (ht : 0 < θ) (m n : ℕ) :
    (∫ t in (0 : ℝ)..1, centered k θ m t * centered k θ n t) =
      mu k θ (m+n) - mu k θ m * mu k θ n := by
  have he : ∀ t, centered k θ m t * centered k θ n t =
      kernel k θ (m+n) t - mu k θ m * kernel k θ n t -
        mu k θ n * kernel k θ m t + mu k θ m * mu k θ n := fun t ↦ by
    simp only [centered, kernel, pow_add]; ring
  simp_rw [he]
  rw [integral_add, integral_sub, integral_sub,
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
      kernel_mu hk ht, kernel_mu hk ht, kernel_mu hk ht]
  ring
  all_goals
    try unfold kernel
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem projection_integral {θ : ℝ} (hk : 0 < k) (ht : 0 < θ) (a b : ℕ) :
    projection k a b θ = ((a : ℝ) + b) * (a / (b : ℝ)) *
      ∫ t in (0 : ℝ)..1, (centered k θ b t - (a / (b : ℝ))⁻¹ * centered k θ a t)^2 := by
  let r := (a / (b : ℝ))⁻¹
  have he : ∀ t, (centered k θ b t - r * centered k θ a t)^2 =
      centered k θ b t * centered k θ b t -
      (2*r) * (centered k θ a t * centered k θ b t) +
      r^2 * (centered k θ a t * centered k θ a t) := fun t ↦ by ring
  unfold r at he
  simp_rw [he]
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul,
    centered_product hk ht, centered_product hk ht, centered_product hk ht]
  · simp only [projection, two_mul]
    ring
  all_goals
    unfold centered kernel
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem kernel_base {θ : ℝ} (hk : 0 < k) (ht : 0 < θ) (ht1 : θ < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ 1 - θ / k * t ∧ 1 - θ / k * t ≤ 1 :=
  have hd : 0 < θ / k := div_pos ht (Nat.cast_pos.mpr hk)
  have hd' : θ / k ≤ 1 := (div_le_one (Nat.cast_pos.mpr hk)).mpr
    (ht1.le.trans (Nat.one_le_cast.mpr hk))
  ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hd.le ht').trans hd'),
    sub_le_self _ (mul_nonneg hd.le ht0)⟩

theorem lower_endpoint {θ N p ε : ℝ} (hk : 0 < k) (ht : 0 < θ) (ht1 : θ < 1)
    (hn : 0 < N) (hp : 0 < p) (he : 0 ≤ ε) (m : ℕ) :
    p*N * (∫ t in (0 : ℝ)..min 1 (ε / (N*p)), kernel k θ m t) ≤ ε := by
  let x := min 1 (ε / (N*p))
  have h0 : 0 ≤ x := le_min zero_le_one (div_nonneg he (mul_pos hn hp).le)
  have hx : x ≤ 1 := min_le_left _ _
  have hi : (∫ t in (0 : ℝ)..x, kernel k θ m t) ≤ ∫ _t in (0 : ℝ)..x, (1 : ℝ) :=
    integral_mono_on h0 ((kernel_continuous k θ m).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun t h ↦
        have hb := kernel_base hk ht ht1 h.1 (h.2.trans hx)
        pow_le_one₀ hb.1 hb.2)
  rw [integral_const, smul_eq_mul, mul_one, sub_zero] at hi
  rw [mul_comm p N]
  exact (mul_le_mul_of_nonneg_left (hi.trans (min_le_right _ _)) (mul_pos hn hp).le).trans
    (mul_div_cancel₀ ε (mul_pos hn hp).ne').le

theorem upper_endpoint {θ N p L η : ℝ} (hk : 0 < k) (ht1 : θ < 1)
    (hn : 0 < N) (hp : 0 < p) (hpt : p ≤ θ) (hL : 0 ≤ L)
    (he : 0 < η) {m : ℕ} (hm : η*N ≤ m) :
    p*N * (∫ t in min 1 (L / (N*p))..1, kernel k θ m t) ≤
      k / η * Real.exp (-(η * L / k)) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht := hp.trans_le hpt
  have hn' := mul_pos hn hp
  by_cases h : 1 ≤ L / (N*p)
  · rw [min_eq_left h, integral_same, mul_zero]
    exact mul_nonneg (div_pos hk' he).le (Real.exp_nonneg _)
  rw [min_eq_right (le_of_not_ge h), kernel_integral hk ht]
  let x := L / (N*p)
  let C : ℝ := θ / k * (m+1 : ℝ)
  have hx : 0 ≤ x := div_nonneg hL hn'.le
  have hx' : x ≤ 1 := le_of_not_ge h
  have hc : 0 < C := mul_pos (div_pos ht hk') (by positivity)
  have hb : η / k * (N*p) ≤ C := calc
    _ = p / k * (η*N) := by ring
    _ ≤ θ / k * (m+1 : ℝ) := mul_le_mul (div_le_div_of_nonneg_right hpt hk'.le)
      (hm.trans (le_add_of_nonneg_right zero_le_one)) (mul_pos he hn).le (div_pos ht hk').le
  have hscale : p*N / C ≤ k / η :=
    (div_le_div_iff₀ hc he).mpr (by
      calc
        _ = (k : ℝ) * (η / k * (N*p)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hb hk'.le)
  have hcomp : η*L/k ≤ C*x := calc
    _ = η / k * (N*p) * x := by unfold x; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hx
  have hkernel : kernel k θ (m+1) x ≤ Real.exp (-(η*L/k)) := calc
    _ ≤ Real.exp (-(C*x)) := by
      have hu := tail_bound hk ((mul_le_of_le_one_right ht.le hx').trans_lt ht1) m
      rw [show θ*x/(k:ℝ) = θ/k*x by ring,
          show ((m:ℝ)+1)*(θ*x)/k = C*x by unfold C; ring] at hu
      exact hu
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hcomp)
  have he1 : 0 ≤ kernel k θ (m+1) 1 :=
    pow_nonneg (kernel_base hk ht ht1 zero_le_one le_rfl).1 _
  rw [← mul_div_assoc, mul_comm (p*N), mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ he1).trans hkernel)
    (div_pos (mul_pos hp hn) hc).le |>.trans
    (mul_le_mul_of_nonneg_right hscale (Real.exp_nonneg _))

theorem mu_square_bound {θ N p η : ℝ} (hk : 0 < k) (ht1 : θ < 1)
    (hn : 0 < N) (hp : 0 < p) (hpt : p ≤ θ)
    (he : 0 < η) {m : ℕ} (hm : η*N ≤ m) :
    p*N * (mu k θ m)^2 ≤ (k / η)^2 / (N*p) := by
  have ht := hp.trans_le hpt
  have hu := upper_endpoint hk ht1 hn hp hpt (le_refl (0 : ℝ)) he hm
  simp only [zero_div, min_eq_right zero_le_one, kernel_mu hk ht,
    mul_zero, neg_zero, Real.exp_zero, mul_one] at hu
  have hk' := (Nat.cast_pos (α := ℝ)).mpr hk
  have hb := kernel_base hk ht ht1 zero_le_one le_rfl
  rw [mul_one] at hb
  have hμ : 0 ≤ mu k θ m :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hb.1 hb.2)) (by positivity)
  rw [le_div_iff₀ (mul_pos hn hp), show p*N * (mu k θ m)^2 * (N*p) =
    (p*N * mu k θ m)^2 by ring]
  exact pow_le_pow_left₀ (mul_nonneg (mul_pos hp hn).le hμ) hu _

theorem kernel_product (k : ℕ) (θ : ℝ) (a b : ℕ) (t : ℝ) :
    kernel k θ a t * kernel k θ b t = kernel k θ (a+b) t :=
  (pow_add _ a b).symm

theorem centered_bound {θ : ℝ} (hk : 0 < k) (ht : 0 < θ) (ht1 : θ < 1)
    (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht' : t ≤ 1) : |centered k θ m t| ≤ 1 := by
  have hb := kernel_base hk ht ht1 ht0 ht'
  have hg : 0 ≤ kernel k θ m t := pow_nonneg hb.1 _
  have hg' : kernel k θ m t ≤ 1 := pow_le_one₀ hb.1 hb.2
  have hi : 0 ≤ mu k θ m := by
    rw [← kernel_mu hk ht]
    exact integral_nonneg zero_le_one (fun x hx ↦
      pow_nonneg (kernel_base hk ht ht1 hx.1 hx.2).1 _)
  have hi' : mu k θ m ≤ 1 := by
    have hu := lower_endpoint hk ht ht1 zero_lt_one zero_lt_one zero_le_one m
    simpa only [one_mul, div_one, min_self, kernel_mu hk ht] using hu
  exact abs_le.mpr ⟨by unfold centered; linarith, by unfold centered; linarith⟩

theorem ratio_multiplier (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) + b * (a / (b : ℝ))^2 = ((a : ℝ) + b) * (a / (b : ℝ)) := by
  field_simp
  ring

theorem projection_as_sum {θ : ℝ} (hk : 0 < k) (ht : 0 < θ) (a b : ℕ) (hb : 0 < b) :
    ((a : ℝ) + b * (a / (b : ℝ))^2) *
      (∫ t in (0 : ℝ)..1, (centered k θ b t - (a / (b : ℝ))⁻¹ * centered k θ a t)^2) =
        projection k a b θ := by
  rw [ratio_multiplier a b hb, projection_integral hk ht]

theorem edge_ge (k : ℕ) (hl : 0 < l) (hl1 : l < 1) : (k : ℝ) ≤ edge k l := by
  have hd : 0 ≤ diff l := (diff_identity hl hl1).symm ▸
    div_nonneg (sq_nonneg (2*l-1)) (mul_pos hl (sub_pos.mpr hl1)).le
  unfold diff at hd
  unfold edge
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd]

theorem balanced (k : ℕ) : input k (1/2) = 0 ∧ edge k (1/2) = k ∧ total k (1/2) = k := by
  norm_num [input, edge, total, diff, odds]

theorem single_balanced : total 1 (1/2) = 1 := by
  simpa using (balanced 1).2.2

end Peaks281.Asym

-- Type and axiom checks
#check @Peaks281.Asym.mu
#print axioms Peaks281.Asym.mu
#check @Peaks281.Asym.tail_bound
#print axioms Peaks281.Asym.tail_bound
#check @Peaks281.Asym.shifted
#print axioms Peaks281.Asym.shifted
#check @Peaks281.Asym.scale
#print axioms Peaks281.Asym.scale
#check @Peaks281.Asym.num
#print axioms Peaks281.Asym.num
#check @Peaks281.Asym.Regime
#print axioms Peaks281.Asym.Regime
#check @Peaks281.Asym.star
#print axioms Peaks281.Asym.star
#check @Peaks281.Asym.odds
#print axioms Peaks281.Asym.odds
#check @Peaks281.Asym.ratio
#print axioms Peaks281.Asym.ratio
#check @Peaks281.Asym.mean
#print axioms Peaks281.Asym.mean
#check @Peaks281.Asym.edge
#print axioms Peaks281.Asym.edge
#check @Peaks281.Asym.diff
#print axioms Peaks281.Asym.diff
#check @Peaks281.Asym.input
#print axioms Peaks281.Asym.input
#check @Peaks281.Asym.total
#print axioms Peaks281.Asym.total
#check @Peaks281.Asym.Regime.hnum
#print axioms Peaks281.Asym.Regime.hnum
#check @Peaks281.Asym.Regime.hother
#print axioms Peaks281.Asym.Regime.hother
#check @Peaks281.Asym.Regime.hratio
#print axioms Peaks281.Asym.Regime.hratio
#check @Peaks281.Asym.Regime.hstar
#print axioms Peaks281.Asym.Regime.hstar
#check @Peaks281.Asym.Regime.star_ratio
#print axioms Peaks281.Asym.Regime.star_ratio
#check @Peaks281.Asym.Regime.scaled
#print axioms Peaks281.Asym.Regime.scaled
#check @Peaks281.Asym.Regime.mean_limit
#print axioms Peaks281.Asym.Regime.mean_limit
#check @Peaks281.Asym.Regime.edge_limit
#print axioms Peaks281.Asym.Regime.edge_limit
#check @Peaks281.Asym.Regime.htwo
#print axioms Peaks281.Asym.Regime.htwo
#check @Peaks281.Asym.Regime.hsum
#print axioms Peaks281.Asym.Regime.hsum
#check @Peaks281.Asym.Regime.hinv
#print axioms Peaks281.Asym.Regime.hinv
#check @Peaks281.Asym.Regime.hcentering
#print axioms Peaks281.Asym.Regime.hcentering
#check @Peaks281.Asym.projection
#print axioms Peaks281.Asym.projection
#check @Peaks281.Asym.input_identity
#print axioms Peaks281.Asym.input_identity
#check @Peaks281.Asym.Regime.projection_limit
#print axioms Peaks281.Asym.Regime.projection_limit
#check @Peaks281.Asym.diff_identity
#print axioms Peaks281.Asym.diff_identity
#check @Peaks281.Asym.total_identity
#print axioms Peaks281.Asym.total_identity
#check @Peaks281.Asym.total_pos
#print axioms Peaks281.Asym.total_pos
#check @Peaks281.Asym.bound
#print axioms Peaks281.Asym.bound
#check @Peaks281.Asym.bound_limit
#print axioms Peaks281.Asym.bound_limit
#check @Peaks281.Asym.errBound
#print axioms Peaks281.Asym.errBound
#check @Peaks281.Asym.Regime.errBound_limit
#print axioms Peaks281.Asym.Regime.errBound_limit
#check @Peaks281.Asym.Regime.remainder_limit
#print axioms Peaks281.Asym.Regime.remainder_limit
#check @Peaks281.Asym.Regime.conditionalMeanVariance_limit
#print axioms Peaks281.Asym.Regime.conditionalMeanVariance_limit
#check @Peaks281.Asym.Regime.variance_limit
#print axioms Peaks281.Asym.Regime.variance_limit
#check @Peaks281.Asym.Regime.concentration
#print axioms Peaks281.Asym.Regime.concentration
#check @Peaks281.Asym.Regime.edge_l2_limit
#print axioms Peaks281.Asym.Regime.edge_l2_limit
#check @Peaks281.Asym.kernel
#print axioms Peaks281.Asym.kernel
#check @Peaks281.Asym.centered
#print axioms Peaks281.Asym.centered
#check @Peaks281.Asym.kernel_continuous
#print axioms Peaks281.Asym.kernel_continuous
#check @Peaks281.Asym.kernel_integral
#print axioms Peaks281.Asym.kernel_integral
#check @Peaks281.Asym.kernel_mu
#print axioms Peaks281.Asym.kernel_mu
#check @Peaks281.Asym.centered_product
#print axioms Peaks281.Asym.centered_product
#check @Peaks281.Asym.projection_integral
#print axioms Peaks281.Asym.projection_integral
#check @Peaks281.Asym.kernel_base
#print axioms Peaks281.Asym.kernel_base
#check @Peaks281.Asym.lower_endpoint
#print axioms Peaks281.Asym.lower_endpoint
#check @Peaks281.Asym.upper_endpoint
#print axioms Peaks281.Asym.upper_endpoint
#check @Peaks281.Asym.mu_square_bound
#print axioms Peaks281.Asym.mu_square_bound
#check @Peaks281.Asym.kernel_product
#print axioms Peaks281.Asym.kernel_product
#check @Peaks281.Asym.centered_bound
#print axioms Peaks281.Asym.centered_bound
#check @Peaks281.Asym.ratio_multiplier
#print axioms Peaks281.Asym.ratio_multiplier
#check @Peaks281.Asym.projection_as_sum
#print axioms Peaks281.Asym.projection_as_sum
#check @Peaks281.Asym.edge_ge
#print axioms Peaks281.Asym.edge_ge
#check @Peaks281.Asym.balanced
#print axioms Peaks281.Asym.balanced
#check @Peaks281.Asym.single_balanced
#print axioms Peaks281.Asym.single_balanced
