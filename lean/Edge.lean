import Model
import CF
open MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace Peaks281.Edge

section
variable {a b k : ℕ} (l : Label a b) (c : Colors a b k)

def needed (v : Vertex a b) (d : Fin a × Fin b) : Prop :=
  (v = .inl d.1 ∧ c v = c (.inr d.2) ∧ l v < l (.inr d.2)) ∨
  (v = .inr d.2 ∧ c v = c (.inl d.1) ∧ l v < l (.inl d.1))

def block (v : Vertex a b) := Finset.univ.filter (needed l c v)

lemma mem_block (v : Vertex a b) (d : Fin a × Fin b) :
    d ∈ block l c v ↔ needed l c v d :=
  by simp [block]

lemma unique {v w : Vertex a b} {d : Fin a × Fin b}
    (hv : needed l c v d) (hw : needed l c w d) : v = w :=
  by
    rcases hv with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;>
      rcases hw with ⟨rfl, _, h'⟩ | ⟨rfl, _, h'⟩ <;>
        first | rfl | exact (lt_asymm h h').elim

lemma disjoint (s : Finset (Vertex a b)) :
    (↑s : Set (Vertex a b)).PairwiseDisjoint (block l c) :=
  fun v _ w _ h => Finset.disjoint_left.mpr fun d hd hd' =>
    h (unique l c ((mem_block l c v d).mp hd) ((mem_block l c w d).mp hd'))

def event (v : Vertex a b) : Set (Edges a b) := {e | peak (l, c, e) v}

def zeroSet (s : Finset (Fin a × Fin b)) : Set (Edges a b) :=
  (s : Set (Fin a × Fin b)).pi (fun _ => {false})

lemma event_eq (v : Vertex a b) : event l c v = zeroSet (block l c v) :=
  Set.ext fun e =>
  show peak (l,c,e) v ↔ ∀ d ∈ block l c v, e d = false from
  ⟨fun hp d hd => by
    rcases (mem_block l c v d).mp hd with ⟨rfl, hc, hl⟩ | ⟨rfl, hc, hl⟩
    · exact Bool.eq_false_iff.mpr fun h => hl.not_ge (hp (.inr d.2) h hc)
    · exact Bool.eq_false_iff.mpr fun h => hl.not_ge (hp (.inl d.1) h hc),
   fun h w hj hc => by
    cases v with
    | inl i =>
      cases w with
      | inl _ => exact False.elim hj
      | inr j => exact le_of_not_gt fun hlt =>
          Bool.false_ne_true ((h (i,j) ((mem_block l c _ _).mpr (.inl ⟨rfl, hc, hlt⟩))).symm.trans hj)
    | inr j =>
      cases w with
      | inr _ => exact False.elim hj
      | inl i => exact le_of_not_gt fun hlt =>
          Bool.false_ne_true ((h (i,j) ((mem_block l c _ _).mpr (.inr ⟨rfl, hc, hlt⟩))).symm.trans hj)⟩

lemma inter_eq (s : Finset (Vertex a b)) :
    (⋂ v ∈ s, event l c v) = zeroSet (s.biUnion (block l c)) :=
  Set.ext fun e => by
    simp only [event_eq, Set.mem_iInter, zeroSet, Set.mem_pi,
      Finset.mem_coe, Finset.mem_biUnion, Set.mem_singleton_iff]
    exact ⟨fun h d ⟨v, hv, hd⟩ => h v hv d hd, fun h v hv d hd => h d ⟨v, hv, hd⟩⟩


end

variable {k : ℕ} (r : Row)
abbrev edgesLaw := (Measure.pi (fun _ : Fin r.a × Fin r.b => r.coin) : Measure (Edges r.a r.b))

lemma zeroSet_prob (s : Finset (Fin r.a × Fin r.b)) :
    edgesLaw r (zeroSet s) = ∏ _ ∈ s, r.coin {false} :=
  Measure.pi_pi_finset (fun _ => r.coin) (fun _ => {false}) s

lemma coin_prob : r.coin.real {false} = 1 - r.p :=
  bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false)
    ⟨r.p, r.hp.le, r.hlt.le⟩ (measurableSet_singleton false) (by simp) rfl

variable (l : Label r.a r.b) (c : Colors r.a r.b k)

lemma sets_indep : iIndepSet (event l c) (edgesLaw r) :=
  (iIndepSet_iff_meas_biInter (fun _ => MeasurableSet.of_discrete)).mpr fun s =>
    calc
    _ = ∏ _ ∈ s.biUnion (block l c), r.coin {false} := by
      rw [inter_eq, zeroSet_prob]
    _ = ∏ v ∈ s, ∏ _ ∈ block l c v, r.coin {false} :=
      Finset.prod_biUnion (disjoint l c s)
    _ = _ := Finset.prod_congr rfl fun v _ => by rw [event_eq, zeroSet_prob]

def indicator (v : Vertex r.a r.b) := (event l c v).indicator (fun _ => (1 : ℝ))

lemma indicators_indep : iIndepFun (indicator r l c) (edgesLaw r) :=
  (sets_indep r l c).iIndepFun_indicator

def h (v : Vertex r.a r.b) := (block l c v).card
def q (v : Vertex r.a r.b) := (1 - r.p) ^ h r l c v

lemma prob (v : Vertex r.a r.b) : (edgesLaw r).real (event l c v) = q r l c v := by
  rw [measureReal_def, event_eq, zeroSet_prob, Finset.prod_const, ENNReal.toReal_pow]
  exact congrArg (fun x : ℝ => x ^ (block l c v).card) (coin_prob r)

lemma mean_indicator (v : Vertex r.a r.b) :
    ∫ e, indicator r l c v e ∂edgesLaw r = q r l c v :=
  (integral_indicator_one MeasurableSet.of_discrete).trans (prob r l c v)


lemma indicator_memLp (v : Vertex r.a r.b) : MemLp (indicator r l c v) 2 (edgesLaw r) :=
  (memLp_const (1 : ℝ)).indicator MeasurableSet.of_discrete

lemma indicator_sq (v : Vertex r.a r.b) : (indicator r l c v)^2 = indicator r l c v :=
  funext fun e => by
    simp only [Pi.pow_apply, indicator, Set.indicator]
    split <;> simp

lemma var_indicator (v : Vertex r.a r.b) :
    variance (indicator r l c v) (edgesLaw r) = q r l c v - (q r l c v)^2 := by
  rw [variance_eq_sub (indicator_memLp r l c v), indicator_sq, mean_indicator]

lemma count_sum (e : Edges r.a r.b) :
    count (l,c,e) = ∑ v, indicator r l c v e :=
  Finset.sum_congr rfl fun v _ => by
    by_cases hv : peak (l,c,e) v <;> simp [indicator, Set.indicator, event, hv]

def M := ∑ v, q r l c v
def Q := ∑ v, (q r l c v - (q r l c v)^2)

lemma mean_count : ∫ e, count (l,c,e) ∂edgesLaw r = M r l c :=
  calc
  _ = ∫ e, ∑ v, indicator r l c v e ∂edgesLaw r :=
    congrArg (fun f => ∫ e, f e ∂edgesLaw r) (funext (count_sum r l c))
  _ = ∑ v, ∫ e, indicator r l c v e ∂edgesLaw r :=
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)
  _ = _ := Finset.sum_congr rfl fun v _ => mean_indicator r l c v

lemma var_count : variance (fun e => count (l,c,e)) (edgesLaw r) = Q r l c :=
  have he : (fun e => count (l,c,e)) = ∑ v, indicator r l c v :=
    funext fun e => (count_sum r l c e).trans (Finset.sum_apply _ _ _).symm
  calc
  _ = variance (∑ v, indicator r l c v) (edgesLaw r) := congrArg (variance · (edgesLaw r)) he
  _ = ∑ v, variance (indicator r l c v) (edgesLaw r) :=
    IndepFun.variance_sum (fun v _ => indicator_memLp r l c v)
      (fun _ _ _ _ hne => (indicators_indep r l c).indepFun hne)
  _ = _ := Finset.sum_congr rfl fun v _ => var_indicator r l c v

lemma Q_eq : Q r l c = M r l c - ∑ v, (1 - (2*r.p-r.p^2)) ^ h r l c v :=
  have hq (v : Vertex r.a r.b) :
      (q r l c v)^2 = (1 - (2*r.p-r.p^2)) ^ h r l c v := by
    rw [q, ← pow_mul, mul_comm, pow_mul, show (1 - r.p)^2 = 1 - (2*r.p-r.p^2) by ring]
  by simp only [Q, hq, Finset.sum_sub_distrib, M]


lemma shifted_second (m : ℝ) :
    ∫ e, (count (l,c,e) - m)^2 ∂edgesLaw r = Q r l c + (M r l c - m)^2 :=
  have h : MemLp (fun e => count (l,c,e) - m) 2 (edgesLaw r) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  have hq : variance (fun e => count (l,c,e) - m) (edgesLaw r) = Q r l c :=
    (variance_sub_const (X := fun e => count (l,c,e))
      Measurable.of_discrete.aestronglyMeasurable m).trans (var_count r l c)
  have hm : ∫ e, count (l,c,e) - m ∂edgesLaw r = M r l c - m := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite, mean_count,
      integral_const, probReal_univ, one_smul]
  have he := (variance_eq_sub h).symm.trans hq
  by
    rw [hm] at he
    exact sub_eq_iff_eq_add.mp he

abbrev labelsLaw (r : Row) : Measure (Label r.a r.b) := uniformOn Set.univ
abbrev colorsLaw (k : ℕ) (r : Row) : Measure (Colors r.a r.b k) :=
  Measure.pi (fun _ => uniformOn Set.univ)


lemma law_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Sample r.a r.b k → E) :
    ∫ ω, f ω ∂law k r = ∫ l, ∫ c, ∫ e, f (l,c,e) ∂edgesLaw r ∂colorsLaw k r ∂labelsLaw r :=
  (integral_prod f (μ := labelsLaw r) (ν := (colorsLaw k r).prod (edgesLaw r))
    Integrable.of_finite).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun l =>
      integral_prod (fun x => f (l,x)) Integrable.of_finite))

lemma mean_law : mean k r = ∫ l, ∫ c, M r l c ∂colorsLaw k r ∂labelsLaw r := by
  simp only [mean, law_integral r, mean_count]

lemma variance_law : varS k r =
    ∫ l, ∫ c, Q r l c + (M r l c - mean k r)^2 ∂colorsLaw k r ∂labelsLaw r := by
  rw [varS, variance_eq_integral Measurable.of_discrete.aemeasurable, law_integral r]
  simp only [shifted_second, mean]

def noise (v : Vertex r.a r.b) (e : Edges r.a r.b) := indicator r l c v e - q r l c v

lemma noise_indep : iIndepFun (noise r l c) (edgesLaw r) :=
  (indicators_indep r l c).comp (fun v x => x - q r l c v)
    (fun _ => measurable_id.sub measurable_const)

lemma noise_mean (v : Vertex r.a r.b) : ∫ e, noise r l c v e ∂edgesLaw r = 0 := by
  unfold noise
  rw [integral_sub Integrable.of_finite Integrable.of_finite, mean_indicator, integral_const,
    probReal_univ, one_smul, sub_self]

lemma noise_abs (v : Vertex r.a r.b) (e : Edges r.a r.b) : |noise r l c v e| ≤ 1 :=
  have h0 : 0 ≤ q r l c v := pow_nonneg (sub_nonneg.mpr r.hlt.le) _
  have h1 : q r l c v ≤ 1 := pow_le_one₀ (sub_nonneg.mpr r.hlt.le) (sub_le_self _ r.hp.le)
  have hi : 0 ≤ indicator r l c v e ∧ indicator r l c v e ≤ 1 := by
    simp only [indicator, Set.indicator]
    split <;> simp
  abs_le.mpr ⟨by unfold noise; linarith [hi.1], by unfold noise; linarith [hi.2]⟩

lemma noise_sum (e : Edges r.a r.b) :
    ∑ v, noise r l c v e = count (l,c,e) - M r l c := by
  simp only [noise, Finset.sum_sub_distrib, count_sum r l c, M]

lemma noise_var :
    ∑ v, variance (noise r l c v) (edgesLaw r) = Q r l c :=
  Finset.sum_congr rfl fun v _ =>
    (variance_sub_const (X := indicator r l c v) Measurable.of_discrete.aestronglyMeasurable
      (q r l c v)).trans (var_indicator r l c v)

open Complex

def phase (t x : ℝ) := cexp ((t : ℂ) * x * I)

lemma noise_cf {L z : ℝ} (hz : |z| ≤ L) :
    ‖(∫ e, phase (z * √r.p) (count (l,c,e) - M r l c) ∂edgesLaw r) -
      (Real.exp (-(z^2 * r.p * Q r l c / 2)) : ℂ)‖ ≤
    CF.K L 1 * L^3 * (√r.p)^3 * Q r l c :=
  by
    simpa only [phase, noise_var, noise_sum] using
      CF.equation16_integral Finset.univ (fun _ => Measurable.of_discrete.aemeasurable)
        (noise_indep r l c) zero_le_one
        (fun v => Filter.Eventually.of_forall (noise_abs r l c v))
        (noise_mean r l c) r.hp.le r.hlt.le hz

lemma phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := by
  rw [phase, ← ofReal_mul, norm_exp_ofReal_mul_I]

lemma phase_factor (t x y m : ℝ) :
    phase t (x - m) = phase t (y - m) * phase t (x - y) := by
  simp only [phase, ← Complex.exp_add, ofReal_sub]
  congr 1
  ring

lemma cf_factor (m t : ℝ) :
    (∫ e, phase t (count (l,c,e) - m) ∂edgesLaw r) =
    phase t (M r l c - m) * ∫ e, phase t (count (l,c,e) - M r l c) ∂edgesLaw r :=
  (integral_congr_ae (Filter.Eventually.of_forall fun e =>
    phase_factor t (count (l,c,e)) (M r l c) m)).trans (integral_const_mul _ _)

theorem conditional_cf {L z : ℝ} (hz : |z| ≤ L) :
    ‖(∫ e, phase (z * √r.p) (count (l,c,e) - mean k r) ∂edgesLaw r) -
      phase (z * √r.p) (M r l c - mean k r) *
        (Real.exp (-(z^2 * r.p * Q r l c / 2)) : ℂ)‖ ≤
    CF.K L 1 * L^3 * (√r.p)^3 * Q r l c := by
  rw [cf_factor, ← mul_sub, norm_mul, phase_norm, one_mul]
  exact noise_cf r l c hz

lemma integral_err {α : Type} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} [IsFiniteMeasure μ] {f g : α → ℂ} {b : α → ℝ} {C : ℝ}
    (he : ∀ a, ‖f a - g a‖ ≤ C * b a) :
    ‖(∫ a, f a ∂μ) - ∫ a, g a ∂μ‖ ≤ C * ∫ a, b a ∂μ :=
  calc
  _ = ‖∫ a, f a - g a ∂μ‖ :=
    congrArg norm (integral_sub (f := f) (g := g) Integrable.of_finite Integrable.of_finite).symm
  _ ≤ ∫ a, C * b a ∂μ :=
    norm_integral_le_of_norm_le Integrable.of_finite (Filter.Eventually.of_forall he)
  _ = _ := integral_const_mul _ _

theorem law_cf (k : ℕ) {L z : ℝ} (hz : |z| ≤ L) :
    ‖(∫ ω, phase (z * √r.p) (count ω - mean k r) ∂law k r) -
      (∫ l, ∫ c, phase (z * √r.p) (M r l c - mean k r) *
        (Real.exp (-(z^2 * r.p * Q r l c / 2)) : ℂ) ∂colorsLaw k r ∂labelsLaw r)‖ ≤
    CF.K L 1 * L^3 * (√r.p)^3 * ∫ l, ∫ c, Q r l c ∂colorsLaw k r ∂labelsLaw r := by
  rw [law_integral r]
  exact integral_err fun l => integral_err fun c => conditional_cf r l c hz

lemma h_left (i : Fin r.a) : h r l c (.inl i) =
    (Finset.univ.filter fun j : Fin r.b =>
      c (.inl i) = c (.inr j) ∧ l (.inl i) < l (.inr j)).card :=
  let s := Finset.univ.filter fun j : Fin r.b =>
    c (.inl i) = c (.inr j) ∧ l (.inl i) < l (.inr j)
  have he : block l c (.inl i) = s.image (fun j => (i,j)) :=
    Finset.ext fun ⟨x,y⟩ => by
      simp [s, mem_block, needed]
      tauto
  (congrArg Finset.card he).trans
    (Finset.card_image_of_injective s fun _ _ h => congrArg Prod.snd h)

lemma h_right (j : Fin r.b) : h r l c (.inr j) =
    (Finset.univ.filter fun i : Fin r.a =>
      c (.inr j) = c (.inl i) ∧ l (.inr j) < l (.inl i)).card :=
  let s := Finset.univ.filter fun i : Fin r.a =>
    c (.inr j) = c (.inl i) ∧ l (.inr j) < l (.inl i)
  have he : block l c (.inr j) = s.image (fun i => (i,j)) :=
    Finset.ext fun ⟨x,y⟩ => by
      simp [s, mem_block, needed]
      tauto
  (congrArg Finset.card he).trans
    (Finset.card_image_of_injective s fun _ _ h => congrArg Prod.fst h)

#check prob
#check indicators_indep
#check mean_count
#check var_count
#check variance_law
#check conditional_cf
#check law_cf
#print axioms event_eq
#print axioms h_left
#print axioms h_right
#print axioms prob
#print axioms indicators_indep
#print axioms mean_count
#print axioms var_count
#print axioms Q_eq
#print axioms mean_law
#print axioms variance_law
#print axioms conditional_cf
#print axioms law_cf
#eval Lean.versionString
end Peaks281.Edge
end
