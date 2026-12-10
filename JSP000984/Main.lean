import JSP000984.Characters

open Filter Finset BigOperators
open scoped Classical

namespace JSP000984

/-! ### Erdős-Hall (1976) iterative stage parameters and recurrences -/

/-- Exponent `a_r = 2^r + 3` from Erdős-Hall (1976), p. 179. -/
def ehA (r : ℕ) : ℕ := 2 ^ r + 3

/-- Offset `b_r` from Erdős-Hall (1976), p. 179: `b_0 = b_1 = 0`, `b_{r+1} = 2 b_r + r + 3`. -/
def ehB : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | r + 2 => 2 * ehB (r + 1) + (r + 1) + 3

lemma ehA_succ (r : ℕ) : ehA (r + 1) + 3 = 2 * ehA r := by
  unfold ehA; rw [pow_succ]; omega

lemma ehB_succ {r : ℕ} (hr : 1 ≤ r) : ehB (r + 1) = 2 * ehB r + r + 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

lemma ehB_le (r : ℕ) (hr : 1 ≤ r) : ehB r ≤ 5 * 2 ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hexact : ∀ m : ℕ, ehB (m + 1) + (m + 1) + 4 = 5 * 2 ^ m := by
    intro m
    induction m with
    | zero => simp [ehB]
    | succ m ih =>
      have hstep : ehB (m + 1 + 1) = 2 * ehB (m + 1) + (m + 1) + 3 := rfl
      rw [hstep, pow_succ]
      omega
  have := hexact k
  simp only [Nat.add_sub_cancel]
  omega

/-- Stage sample size `k_r`: `k_0 = ℓ`, `k_r = ℓ + 6t + 1 + (r - 1)s` for `r ≥ 1`. -/
def kStage (ℓ t s : ℕ) : ℕ → ℕ
  | 0 => ℓ
  | r + 1 => ℓ + 6 * t + 1 + r * s

lemma kStage_succ {ℓ t s r : ℕ} (hr : 1 ≤ r) :
    kStage ℓ t s (r + 1) = kStage ℓ t s r + s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [kStage]
  ring

/-! ### Exceptional element sets and deterministic stage-to-stage bound -/

section StageMachine

variable {G : Type*} [AddCommGroup G] [Fintype G]

open scoped Classical in
/-- `H_r(v)`: elements `g ∈ G` whose representation count violates the `r`-stage band
`[(1 - η')^r · 2^k / n, (1 + η')^r · 2^k / n]`. -/
noncomputable def excSet (η' : ℝ) (r : ℕ) {k : ℕ} (v : Fin k → G) : Finset G :=
  Finset.univ.filter fun g : G ↦
    ¬ ((1 - η') ^ r * ((2 : ℝ) ^ k / (Fintype.card G : ℝ)) ≤ (tupleRep v g : ℝ) ∧
       (tupleRep v g : ℝ) ≤ (1 + η') ^ r * ((2 : ℝ) ^ k / (Fintype.card G : ℝ)))

/-- Deterministic transition from stage `r` to stage `r + 1`:
if `v` satisfies the global upper bound `tupleRep v g ≤ 2^(6t + 1 + (r-1)s) * M0`, then every
`(r + 1)`-exceptional element `g` under `Fin.append v w` must have `hitCount (excSet η' r v) w g ≥ 2`. -/
lemma stage_deterministic {ℓ t s r : ℕ} (hr : 1 ≤ r)
    {η' M0 : ℝ} (hη'_pos : 0 < η') (hη'_lt : η' < 1) (hM0_ge : 1 ≤ M0)
    (hℓ_gt : Fintype.card G < 2 ^ (ℓ + 1))
    (hs_pos : 1 ≤ s) (hs_ge : (1 / η') * M0 ≤ (2 : ℝ) ^ (s - 1))
    (v : Fin (kStage ℓ t s r) → G) (w : Fin s → G)
    (hv_ub : ∀ g : G, (tupleRep v g : ℝ) ≤ (2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * M0)
    (g : G) (hg : g ∈ excSet η' (r + 1) (Fin.append v w)) :
    2 ≤ hitCount (excSet η' r v) w g := by
  classical
  set n := Fintype.card G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨g⟩
  by_contra hlt
  push Not at hlt
  -- `hitCount ≤ 1`: at most one `e : Fin s → Bool` lands in `H := excSet η' r v`.
  let H := excSet η' r v
  let badE := Finset.univ.filter fun e : Fin s → Bool ↦ g - subsetSum w e ∈ H
  let goodE := Finset.univ.filter fun e : Fin s → Bool ↦ g - subsetSum w e ∉ H
  have hbad_le : badE.card ≤ 1 := by
    have : badE.card = hitCount (excSet η' r v) w g := rfl
    omega
  have hsplit : badE.card + goodE.card = 2 ^ s := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s → Bool)))
      (p := fun e : Fin s → Bool ↦ g - subsetSum w e ∈ H)
    simpa [badE, goodE] using h1
  have hgood_ge : 2 ^ s - 1 ≤ goodE.card := by omega
  have hgood_le : goodE.card ≤ 2 ^ s := by omega
  have hconv : (tupleRep (Fin.append v w) g : ℝ) =
      ∑ e ∈ goodE, (tupleRep v (g - subsetSum w e) : ℝ) +
      ∑ e ∈ badE, (tupleRep v (g - subsetSum w e) : ℝ) := by
    rw [tupleRep_append, Nat.cast_sum]
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s → Bool))
      (fun e : Fin s → Bool ↦ g - subsetSum w e ∉ H)
      (fun e ↦ (tupleRep v (g - subsetSum w e) : ℝ))
    simpa [goodE, badE] using h.symm
  -- Key inequalities on `2^s` and `2^(kStage r) / n`.
  have h1_le_η2s : 1 ≤ η' * (2 : ℝ) ^ s := by
    have h2s : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hs_pos]
    have h1 : 1 / η' ≤ (2 : ℝ) ^ (s - 1) := by
      calc 1 / η' = (1 / η') * 1 := (mul_one _).symm
        _ ≤ (1 / η') * M0 := mul_le_mul_of_nonneg_left hM0_ge (by positivity)
        _ ≤ (2 : ℝ) ^ (s - 1) := hs_ge
    have h2 : 1 ≤ η' * (2 : ℝ) ^ (s - 1) := by
      have := mul_le_mul_of_nonneg_left h1 hη'_pos.le
      rwa [mul_one_div_cancel hη'_pos.ne'] at this
    rw [h2s]; linarith
  have h2k_eq : (2 : ℝ) ^ (kStage ℓ t s r + s) = (2 : ℝ) ^ s * (2 : ℝ) ^ (kStage ℓ t s r) := by
    rw [pow_add, mul_comm]
  -- Lower bound on `tupleRep (Fin.append v w) g`:
  have hlb : (1 - η') ^ (r + 1) * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ)) ≤
      (tupleRep (Fin.append v w) g : ℝ) := by
    have hgood_lb : (goodE.card : ℝ) * ((1 - η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ))) ≤
        ∑ e ∈ goodE, (tupleRep v (g - subsetSum w e) : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum; intro e he
      have hnotH := (Finset.mem_filter.mp he).2
      have hgood : (1 - η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ)) ≤
          (tupleRep v (g - subsetSum w e) : ℝ) ∧
          (tupleRep v (g - subsetSum w e) : ℝ) ≤
          (1 + η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ)) := by
        simpa [H, excSet] using hnotH
      exact hgood.1
    have hbad_nn : (0 : ℝ) ≤ ∑ e ∈ badE, (tupleRep v (g - subsetSum w e) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have h2s_sub : ((2 : ℝ) ^ s - 1) ≤ (goodE.card : ℝ) := by
      have hge1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
      have : ((2 ^ s - 1 : ℕ) : ℝ) ≤ (goodE.card : ℝ) := by exact_mod_cast hgood_ge
      rwa [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
    have hfac : (1 - η') * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ s - 1 := by linarith
    have hpow_nn : (0 : ℝ) ≤ (1 - η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ)) := by
      have : 0 ≤ 1 - η' := by linarith
      positivity
    calc (1 - η') ^ (r + 1) * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ))
        = ((1 - η') * (2 : ℝ) ^ s) * ((1 - η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ))) := by
            rw [pow_succ', h2k_eq]; ring
      _ ≤ (goodE.card : ℝ) * ((1 - η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_trans hfac h2s_sub) hpow_nn
      _ ≤ ∑ e ∈ goodE, (tupleRep v (g - subsetSum w e) : ℝ) +
          ∑ e ∈ badE, (tupleRep v (g - subsetSum w e) : ℝ) := by linarith
      _ = (tupleRep (Fin.append v w) g : ℝ) := hconv.symm
  -- Upper bound on `tupleRep (Fin.append v w) g`:
  have hub : (tupleRep (Fin.append v w) g : ℝ) ≤
      (1 + η') ^ (r + 1) * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ)) := by
    have hgood_ub : ∑ e ∈ goodE, (tupleRep v (g - subsetSum w e) : ℝ) ≤
        (2 : ℝ) ^ s * ((1 + η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ))) := by
      calc ∑ e ∈ goodE, (tupleRep v (g - subsetSum w e) : ℝ)
          ≤ ∑ _e ∈ goodE, ((1 + η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ))) := by
              apply Finset.sum_le_sum; intro e he
              have hnotH := (Finset.mem_filter.mp he).2
              have hgood : (1 - η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ)) ≤
                  (tupleRep v (g - subsetSum w e) : ℝ) ∧
                  (tupleRep v (g - subsetSum w e) : ℝ) ≤
                  (1 + η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ)) := by
                simpa [H, excSet] using hnotH
              exact hgood.2
        _ = (goodE.card : ℝ) * ((1 + η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ s * ((1 + η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ))) := by
              apply mul_le_mul_of_nonneg_right (by exact_mod_cast hgood_le)
              positivity
    have hbad_ub : ∑ e ∈ badE, (tupleRep v (g - subsetSum w e) : ℝ) ≤
        (2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * M0 := by
      calc ∑ e ∈ badE, (tupleRep v (g - subsetSum w e) : ℝ)
          ≤ ∑ _e ∈ badE, ((2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * M0) :=
              Finset.sum_le_sum fun e _ ↦ hv_ub _
        _ = (badE.card : ℝ) * ((2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * M0) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * ((2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * M0) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_le) (by positivity)
        _ = (2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * M0 := one_mul _
    -- Compare `(2 : ℝ)^(6t + 1 + (r-1)s) * M0` against `η' * (1 + η')^r * 2^(kStage r + s) / n`.
    have hk_eq : kStage ℓ t s r = ℓ + (6 * t + 1 + (r - 1) * s) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
      simp only [kStage, Nat.add_sub_cancel]; ring
    have hM0_le : (2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * M0 ≤
        η' * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ)) := by
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by exact_mod_cast hℓ_gt
      have hhalf : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ ℓ / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        rw [pow_succ] at hn_lt; linarith
      have hηM : M0 ≤ η' * ((2 : ℝ) ^ (s - 1)) := by
        have := mul_le_mul_of_nonneg_left hs_ge hη'_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hη'_pos.ne', one_mul] at this
      have h2s_eq : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hs_pos]
      have hkey : M0 ≤ η' * ((2 : ℝ) ^ ℓ / (n : ℝ)) * (2 : ℝ) ^ s := by
        calc M0 ≤ η' * (2 : ℝ) ^ (s - 1) := hηM
          _ = η' * (1 / 2) * (2 : ℝ) ^ s := by rw [h2s_eq]; ring
          _ ≤ η' * ((2 : ℝ) ^ ℓ / (n : ℝ)) * (2 : ℝ) ^ s := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hhalf hη'_pos.le
      calc (2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * M0
          ≤ (2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * (η' * ((2 : ℝ) ^ ℓ / (n : ℝ)) * (2 : ℝ) ^ s) :=
              mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = η' * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ)) := by
              rw [hk_eq, pow_add, pow_add]; ring
    have h1pow : (1 : ℝ) ≤ (1 + η') ^ r := one_le_pow₀ (by linarith)
    have hM0_le' : (2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * M0 ≤
        η' * (1 + η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ)) := by
      calc _ ≤ η' * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ)) := hM0_le
        _ = 1 * (η' * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ))) := (one_mul _).symm
        _ ≤ (1 + η') ^ r * (η' * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_right h1pow (by positivity)
        _ = η' * (1 + η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ)) := by ring
    calc (tupleRep (Fin.append v w) g : ℝ)
        ≤ (2 : ℝ) ^ s * ((1 + η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r) / (n : ℝ))) +
          η' * (1 + η') ^ r * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ)) := by linarith
      _ = (1 + η') ^ (r + 1) * ((2 : ℝ) ^ (kStage ℓ t s r + s) / (n : ℝ)) := by
            rw [pow_succ', h2k_eq]; ring
  -- Contradiction with `g ∈ excSet η' (r + 1) (Fin.append v w)`!
  have hnot := (Finset.mem_filter.mp hg).2
  exact hnot ⟨by simpa [kStage_succ hr] using hlb, by simpa [kStage_succ hr] using hub⟩

/-- Stage `r` good event `GoodStage`:
`E_0` (prefix of length `ℓ` has `tupleRep ≤ M0`) AND for every `j ∈ {1, ..., r}`,
the prefix of length `kStage j` has `(excSet η' j).card ≤ n * 2^(ehB j) / 2^(ehA j * t)`. -/
def PrefixCast {a b : ℕ} (h : a ≤ b) (v : Fin b → G) : Fin a → G :=
  fun i ↦ v (Fin.castLE h i)

omit [AddCommGroup G] [Fintype G] in
lemma prefixCast_append_left {a b : ℕ} (v : Fin a → G) (w : Fin b → G) :
    PrefixCast (Nat.le_add_right a b) (Fin.append v w) = v := by
  funext i; simp [PrefixCast]

lemma kStage_mono {ℓ t s : ℕ} {i j : ℕ} (hij : i ≤ j) : kStage ℓ t s i ≤ kStage ℓ t s j := by
  cases i with
  | zero =>
    cases j with
    | zero => exact le_rfl
    | succ j => simp only [kStage]; omega
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [kStage]
      have : i ≤ j := by omega
      have := Nat.mul_le_mul_right s this
      omega

lemma le_kStage {ℓ t s : ℕ} (r : ℕ) : ℓ ≤ kStage ℓ t s r :=
  kStage_mono (Nat.zero_le r)

/-- Exact finite-`n` induction for Stages `1, ..., r`:
the fraction of tuples `v : Fin (kStage ℓ t s r) → G` that fail `E_0 ∧ E_1 ∧ ... ∧ E_r` is at most
`(bad_E0 / n^ℓ) + (2 - 1 / 2^(r - 1)) / (η'^2 * 2^t)`. -/
theorem erdos_hall_stages [Nonempty G] {ℓ t s : ℕ}
    {η' M0 : ℝ} (hη'_pos : 0 < η') (hη'_lt : η' < 1) (hM0_ge : 1 ≤ M0)
    (hℓ_gt : Fintype.card G < 2 ^ (ℓ + 1))
    (hs_pos : 1 ≤ s) (hs_ge : (1 / η') * M0 ≤ (2 : ℝ) ^ (s - 1))
    (hs_ub : (2 : ℝ) ^ s ≤ (4 / η') * (2 : ℝ) ^ t)
    (r : ℕ) (hr : 1 ≤ r) :
    let n := Fintype.card G
    let E0 : (Fin ℓ → G) → Prop := fun u ↦ ∀ g : G, (tupleRep u g : ℝ) ≤ M0
    let Good : (Fin (kStage ℓ t s r) → G) → Prop := fun v ↦
      E0 (PrefixCast (le_kStage r) v) ∧
      ((excSet η' r v).card : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (ehB r) / (2 : ℝ) ^ (ehA r * t)
    ((Finset.univ.filter fun v : Fin (kStage ℓ t s r) → G ↦ ¬ Good v).card : ℝ) / (n : ℝ) ^ (kStage ℓ t s r) ≤
      ((Finset.univ.filter fun u : Fin ℓ → G ↦ ¬ E0 u).card : ℝ) / (n : ℝ) ^ ℓ +
        (2 - 1 / (2 : ℝ) ^ (r - 1)) / (η' ^ 2 * (2 : ℝ) ^ t) := by
  classical
  set n := Fintype.card G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  let E0 : (Fin ℓ → G) → Prop := fun u ↦ ∀ g : G, (tupleRep u g : ℝ) ≤ M0
  let p0 : ℝ := ((Finset.univ.filter fun u : Fin ℓ → G ↦ ¬ E0 u).card : ℝ) / (n : ℝ) ^ ℓ
  -- Helper: splitting `Fin (a + b) → G` into `(Fin a → G) × (Fin b → G)` via `Fin.append`.
  have hsplit_append : ∀ (a b : ℕ) (P : (Fin (a + b) → G) → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        ∑ v : Fin a → G, (Finset.univ.filter fun w : Fin b → G ↦ P (Fin.append v w)).card := by
    intro a b P _
    let eqv : (Fin (a + b) → G) ≃ (Fin a → G) × (Fin b → G) :=
      { toFun := fun f ↦ (fun i ↦ f (Fin.castAdd b i), fun j ↦ f (Fin.natAdd a j))
        invFun := fun p ↦ Fin.append p.1 p.2
        left_inv := fun f ↦ by
          funext x; refine Fin.addCases ?_ ?_ x
          · intro i; simp [Fin.append_left]
          · intro j; simp [Fin.append_right]
        right_inv := fun ⟨v, w⟩ ↦ by
          ext i
          · simp [Fin.append_left]
          · simp [Fin.append_right] }
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun f _ ↦ ⟨(eqv f).1, (eqv f).2⟩)
    · intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      have heq : Fin.append (eqv f).1 (eqv f).2 = f := eqv.left_inv f
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hf'⟩⟩
    · intro f1 _ f2 _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact eqv.injective (Prod.ext h.1 h.2)
    · rintro ⟨v, w⟩ h
      rw [Finset.mem_sigma, Finset.mem_filter] at h
      refine ⟨Fin.append v w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2⟩, ?_⟩
      have hr' : eqv (Fin.append v w) = (v, w) := eqv.right_inv (v, w)
      simp [hr']
  -- Prove by induction on `m` where `r = m + 1`!
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m with
  | zero =>
    -- Base case `r = 1`: `k_1 = ℓ + (6t + 1)`, `ehA 1 = 5`, `ehB 1 = 0`, `(2 - 1) / (η'^2 * 2^t) = 1 / (η'^2 * 2^t)`.
    dsimp only
    simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, div_one, ehA, ehB, pow_one]
    have hnorm : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hnorm]
    let k1 := kStage ℓ t s 1
    have hk1_eq : k1 = ℓ + (6 * t + 1) := by simp [k1, kStage]; omega
    -- Split failure of `E0 ∧ E1` into `¬ E0` OR `¬ E1`.
    let bad0 := Finset.univ.filter fun v : Fin k1 → G ↦ ¬ E0 (PrefixCast (le_kStage 1) v)
    let bad1 := Finset.univ.filter fun v : Fin k1 → G ↦
      ¬ (((excSet η' 1 v).card : ℝ) ≤ (n : ℝ) * 1 / (2 : ℝ) ^ ((2 + 3) * t))
    have hsub : (Finset.univ.filter fun v : Fin k1 → G ↦
        ¬ (E0 (PrefixCast (le_kStage 1) v) ∧
          ((excSet η' 1 v).card : ℝ) ≤ (n : ℝ) * 1 / (2 : ℝ) ^ ((2 + 3) * t))) ⊆ bad0 ∪ bad1 := by
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      rw [not_and_or] at h
      rcases h with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    -- Count `bad0`: exactly `(n ^ (6t + 1)) * #{u | ¬ E0 u}`!
    have hbad0_card : (bad0.card : ℝ) / (n : ℝ) ^ k1 = p0 := by
      have hbij0 : bad0.card = (Finset.univ.filter fun u : Fin ℓ → G ↦ ¬ E0 u).card * n ^ (6 * t + 1) := by
        let eqv1 : (Fin k1 → G) ≃ (Fin (ℓ + (6 * t + 1)) → G) := Equiv.arrowCongr (finCongr hk1_eq) (Equiv.refl G)
        have h1 : bad0.card = (Finset.univ.filter fun f : Fin (ℓ + (6 * t + 1)) → G ↦
            ¬ E0 (PrefixCast (Nat.le_add_right ℓ (6 * t + 1)) f)).card := by
          apply Finset.card_bij (fun v _ ↦ eqv1 v)
          · intro v hv
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hcast : PrefixCast (Nat.le_add_right ℓ (6 * t + 1)) (eqv1 v) =
                PrefixCast (le_kStage 1) v := by
              funext i; rfl
            rw [hcast]; exact (Finset.mem_filter.mp hv).2
          · intro v1 _ v2 _ h; exact eqv1.injective h
          · intro f hf
            refine ⟨eqv1.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eqv1.apply_symm_apply f⟩
            have hcast : PrefixCast (le_kStage 1) (eqv1.symm f) =
                PrefixCast (Nat.le_add_right ℓ (6 * t + 1)) f := by
              funext i; rfl
            rw [hcast]; exact (Finset.mem_filter.mp hf).2
        rw [h1, hsplit_append ℓ (6 * t + 1) (fun f ↦ ¬ E0 (PrefixCast (Nat.le_add_right ℓ (6 * t + 1)) f))]
        have hterm : ∀ v : Fin ℓ → G,
            (Finset.univ.filter fun w : Fin (6 * t + 1) → G ↦
              ¬ E0 (PrefixCast (Nat.le_add_right ℓ (6 * t + 1)) (Fin.append v w))).card =
            if ¬ E0 v then n ^ (6 * t + 1) else 0 := by
          intro v
          simp_rw [prefixCast_append_left]
          by_cases hv : ¬ E0 v
          · simp [hv, n]
          · simp [hv]
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      rw [hbij0, Nat.cast_mul, Nat.cast_pow, hk1_eq, pow_add]
      dsimp only [p0]
      field_simp [hn_pos.ne']
      ring
    -- Bound `bad1` via Lemma 4 (`lemma4_variance`) + Markov!
    have hbad1_bound : (bad1.card : ℝ) / (n : ℝ) ^ k1 ≤ 1 / (η' ^ 2 * (2 : ℝ) ^ t) := by
      have hvar := lemma4_variance (G := G) k1
      have hvar_le : ∑ v : Fin k1 → G, ∑ g : G, ((tupleRep v g : ℝ) - (2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 ≤
          (n : ℝ) ^ k1 * (2 : ℝ) ^ k1 := by
        rw [hvar]
        have hle1 : 1 - 1 / (n : ℝ) ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          linarith
        calc (n : ℝ) ^ k1 * (2 : ℝ) ^ k1 * (1 - 1 / (n : ℝ))
            ≤ (n : ℝ) ^ k1 * (2 : ℝ) ^ k1 * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = (n : ℝ) ^ k1 * (2 : ℝ) ^ k1 := mul_one _
      -- For every `v`, `η'^2 * (2^k1 / n)^2 * (excSet η' 1 v).card ≤ ∑ g, (R(g) - 2^k1 / n)^2`.
      have hmarkov_v : ∀ v : Fin k1 → G,
          η' ^ 2 * ((2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 * ((excSet η' 1 v).card : ℝ) ≤
            ∑ g : G, ((tupleRep v g : ℝ) - (2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 := by
        intro v
        calc η' ^ 2 * ((2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 * ((excSet η' 1 v).card : ℝ)
            = ∑ _g ∈ excSet η' 1 v, (η' * ((2 : ℝ) ^ k1 / (n : ℝ))) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ g ∈ excSet η' 1 v, ((tupleRep v g : ℝ) - (2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 := by
                apply Finset.sum_le_sum; intro g hg
                have hnot := (Finset.mem_filter.mp hg).2
                simp only [pow_one] at hnot
                have habs : η' * ((2 : ℝ) ^ k1 / (n : ℝ)) ≤ |(tupleRep v g : ℝ) - (2 : ℝ) ^ k1 / (n : ℝ)| := by
                  by_contra hlt; push Not at hlt
                  have h1 := abs_sub_le_iff.mp hlt.le
                  apply hnot
                  constructor <;> linarith
                calc (η' * ((2 : ℝ) ^ k1 / (n : ℝ))) ^ 2
                    ≤ |(tupleRep v g : ℝ) - (2 : ℝ) ^ k1 / (n : ℝ)| ^ 2 :=
                      pow_le_pow_left₀ (by positivity) habs 2
                  _ = ((tupleRep v g : ℝ) - (2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 := sq_abs _
          _ ≤ ∑ g : G, ((tupleRep v g : ℝ) - (2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ sq_nonneg _)
      -- On `bad1`, `(excSet η' 1 v).card > n / 2^(5t)`.
      have hbad1_lb : (bad1.card : ℝ) * (η' ^ 2 * ((2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 * ((n : ℝ) / (2 : ℝ) ^ (5 * t))) ≤
          (n : ℝ) ^ k1 * (2 : ℝ) ^ k1 := by
        calc _ = ∑ _v ∈ bad1, (η' ^ 2 * ((2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 * ((n : ℝ) / (2 : ℝ) ^ (5 * t))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ bad1, (η' ^ 2 * ((2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 * ((excSet η' 1 v).card : ℝ)) := by
                apply Finset.sum_le_sum; intro v hv
                have hgt : (n : ℝ) / (2 : ℝ) ^ (5 * t) < ((excSet η' 1 v).card : ℝ) := by
                  have h := (Finset.mem_filter.mp hv).2
                  push Not at h
                  simpa using h
                exact mul_le_mul_of_nonneg_left hgt.le (by positivity)
          _ ≤ ∑ v ∈ bad1, ∑ g : G, ((tupleRep v g : ℝ) - (2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 :=
                Finset.sum_le_sum fun v _ ↦ hmarkov_v v
          _ ≤ ∑ v : Fin k1 → G, ∑ g : G, ((tupleRep v g : ℝ) - (2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ ≤ (n : ℝ) ^ k1 * (2 : ℝ) ^ k1 := hvar_le
      -- Now use `2^(k1) / n > 2^(6t)` (since `k1 = ℓ + 6t + 1` and `n < 2^(ℓ + 1)`).
      have h2k1_gt : (n : ℝ) * (2 : ℝ) ^ (6 * t) < (2 : ℝ) ^ k1 := by
        have hn_lt : (n : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by exact_mod_cast hℓ_gt
        have hpow : (2 : ℝ) ^ k1 = (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (6 * t) := by
          rw [hk1_eq, ← pow_add]; congr 1; omega
        rw [hpow]
        exact mul_lt_mul_of_pos_right hn_lt (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      -- Goal: `bad1.card * (η'^2 * 2^t) ≤ 1 * n^k1`.
      have hstep : (bad1.card : ℝ) * (η' ^ 2 * (2 : ℝ) ^ t) * (2 : ℝ) ^ k1 ≤
          (n : ℝ) ^ k1 * (2 : ℝ) ^ k1 := by
        have hcmp : (bad1.card : ℝ) * (η' ^ 2 * (2 : ℝ) ^ t) * (2 : ℝ) ^ k1 ≤
            (bad1.card : ℝ) * (η' ^ 2 * ((2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 * ((n : ℝ) / (2 : ℝ) ^ (5 * t))) := by
          have hcoef : (2 : ℝ) ^ t * (2 : ℝ) ^ k1 ≤ ((2 : ℝ) ^ k1 / (n : ℝ)) ^ 2 * ((n : ℝ) / (2 : ℝ) ^ (5 * t)) := by
            have h6 : (2 : ℝ) ^ (6 * t) = (2 : ℝ) ^ t * (2 : ℝ) ^ (5 * t) := by
              rw [← pow_add]; congr 1; omega
            have hmul : (n : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (5 * t) ≤ (2 : ℝ) ^ k1 := by
              rw [mul_assoc, ← h6]; exact h2k1_gt.le
            have hdiv : (2 : ℝ) ^ t * (2 : ℝ) ^ k1 ≤ (2 : ℝ) ^ k1 * (2 : ℝ) ^ k1 / ((n : ℝ) * (2 : ℝ) ^ (5 * t)) := by
              rw [le_div_iff₀ (by positivity)]
              have := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k1)
              linarith
            convert hdiv using 1
            field_simp [hn_pos.ne']
          have hcoef2 := mul_le_mul_of_nonneg_left hcoef (by positivity : (0 : ℝ) ≤ (bad1.card : ℝ) * η' ^ 2)
          linarith
        exact le_trans hcmp hbad1_lb
      have hcancel := le_of_mul_le_mul_right hstep (by positivity : (0 : ℝ) < (2 : ℝ) ^ k1)
      linarith
    calc ((Finset.univ.filter fun v : Fin k1 → G ↦
            ¬ (E0 (PrefixCast (kStage_mono (Nat.zero_le 1)) v) ∧
              ((excSet η' 1 v).card : ℝ) ≤ (n : ℝ) * 1 / (2 : ℝ) ^ ((2 + 3) * t))).card : ℝ) / (n : ℝ) ^ k1
        ≤ ((bad0 ∪ bad1).card : ℝ) / (n : ℝ) ^ k1 :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ ≤ ((bad0.card : ℝ) + (bad1.card : ℝ)) / (n : ℝ) ^ k1 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_union_le bad0 bad1
      _ = (bad0.card : ℝ) / (n : ℝ) ^ k1 + (bad1.card : ℝ) / (n : ℝ) ^ k1 := add_div _ _ _
      _ ≤ p0 + 1 / (η' ^ 2 * (2 : ℝ) ^ t) := by rw [hbad0_card]; linarith
  | succ m ih =>
    -- Inductive step from `r = m + 1` to `r + 1 = m + 2`!
    set r := m + 1
    have hr1 : 1 ≤ r := Nat.succ_pos m
    dsimp only at ih ⊢
    let kr := kStage ℓ t s r
    let kr1 := kStage ℓ t s (r + 1)
    have hkr1_eq : kr1 = kr + s := kStage_succ hr1
    let GoodR : (Fin kr → G) → Prop := fun v ↦
      E0 (PrefixCast (le_kStage r) v) ∧
      ((excSet η' r v).card : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (ehB r) / (2 : ℝ) ^ (ehA r * t)
    let GoodR1 : (Fin kr1 → G) → Prop := fun v ↦
      E0 (PrefixCast (le_kStage (r + 1)) v) ∧
      ((excSet η' (r + 1) v).card : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (ehB (r + 1)) / (2 : ℝ) ^ (ehA (r + 1) * t)
    -- Re-index `Fin kr1 → G` as `Fin (kr + s) → G`.
    let eqv : (Fin kr1 → G) ≃ (Fin (kr + s) → G) := Equiv.arrowCongr (finCongr hkr1_eq) (Equiv.refl G)
    have hcard_eq : (Finset.univ.filter fun v : Fin kr1 → G ↦ ¬ GoodR1 v).card =
        ∑ v : Fin kr → G, (Finset.univ.filter fun w : Fin s → G ↦ ¬ GoodR1 (eqv.symm (Fin.append v w))).card := by
      have h1 : (Finset.univ.filter fun v : Fin kr1 → G ↦ ¬ GoodR1 v).card =
          (Finset.univ.filter fun f : Fin (kr + s) → G ↦ ¬ GoodR1 (eqv.symm f)).card := by
        apply Finset.card_bij (fun v _ ↦ eqv v)
        · intro v hv
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [eqv.symm_apply_apply]; exact (Finset.mem_filter.mp hv).2
        · intro v1 _ v2 _ h; exact eqv.injective h
        · intro f hf
          exact ⟨eqv.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩,
            eqv.apply_symm_apply f⟩
      rw [h1, hsplit_append kr s (fun f ↦ ¬ GoodR1 (eqv.symm f))]
    -- For each `v : Fin kr → G` satisfying `GoodR v`, bound `#{w | ¬ GoodR1 (eqv.symm (append v w))}` via Lemma 5!
    have hcond : ∀ v : Fin kr → G, GoodR v →
        ((Finset.univ.filter fun w : Fin s → G ↦ ¬ GoodR1 (eqv.symm (Fin.append v w))).card : ℝ) ≤
          (n : ℝ) ^ s / (η' ^ 2 * (2 : ℝ) ^ (t + r)) := by
      intro v hv
      -- First, note `E0` holds on `eqv.symm (Fin.append v w)` automatically because its prefix is `v`'s prefix!
      have hE0_app : ∀ w : Fin s → G,
          E0 (PrefixCast (le_kStage (r + 1)) (eqv.symm (Fin.append v w))) := by
        intro w
        have hpeq : PrefixCast (le_kStage (r + 1)) (eqv.symm (Fin.append v w)) =
            PrefixCast (le_kStage r) v := by
          funext i
          change Fin.append v w (Fin.cast hkr1_eq (Fin.castLE (le_kStage (r + 1)) i)) =
            v (Fin.castLE (le_kStage r) i)
          have hfin : Fin.cast hkr1_eq (Fin.castLE (le_kStage (r + 1)) i) =
              Fin.castAdd s (Fin.castLE (le_kStage r) i) := by ext; rfl
          rw [hfin, Fin.append_left]
        rw [hpeq]; exact hv.1
      -- Also `tupleRep v g ≤ 2^(6t + 1 + (r - 1)s) * M0` follows from `E0` by `tupleRep_append_le`!
      have hv_ub : ∀ g : G, (tupleRep v g : ℝ) ≤ (2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * M0 := by
        have hkr_eq : kr = ℓ + (6 * t + 1 + (r - 1) * s) := by
          simp only [kr, r, kStage, Nat.add_sub_cancel]; omega
        let u0 : Fin ℓ → G := PrefixCast (le_kStage r) v
        let u1 : Fin (6 * t + 1 + (r - 1) * s) → G := fun j ↦
          v (Fin.cast hkr_eq.symm (Fin.natAdd ℓ j))
        have hx_eq : ∀ i : Fin kr, Fin.append u0 u1 (finCongr hkr_eq i) = v i := by
          intro i
          by_cases hi : i.1 < ℓ
          · have h1 : finCongr hkr_eq i = Fin.castAdd (6 * t + 1 + (r - 1) * s) ⟨i.1, hi⟩ := by
              ext; simp
            rw [h1, Fin.append_left]; rfl
          · have h2 : finCongr hkr_eq i = Fin.natAdd ℓ ⟨i.1 - ℓ, by omega⟩ := by
              ext; simp; omega
            rw [h2, Fin.append_right]
            simp only [u1]; congr 1; ext; simp; omega
        have hv_rep : ∀ g : G, tupleRep v g = tupleRep (Fin.append u0 u1) g := by
          intro g
          unfold tupleRep
          apply Finset.card_bij (fun e _ ↦ fun x : Fin (ℓ + (6 * t + 1 + (r - 1) * s)) ↦ e (Fin.cast hkr_eq.symm x))
          · intro e he
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hsum : subsetSum (Fin.append u0 u1) (fun x ↦ e (Fin.cast hkr_eq.symm x)) = subsetSum v e := by
              unfold subsetSum
              rw [← Equiv.sum_comp (finCongr hkr_eq)]
              apply Finset.sum_congr rfl; intro i _
              rw [hx_eq i]
              have hci : Fin.cast hkr_eq.symm (finCongr hkr_eq i) = i := by ext; rfl
              dsimp only
              simp only [hci]
            exact hsum.trans (Finset.mem_filter.mp he).2
          · intro e1 _ e2 _ heq
            funext i
            have := congrFun heq (Fin.cast hkr_eq i)
            simpa using this
          · intro e' he'
            refine ⟨fun i ↦ e' (Fin.cast hkr_eq i), ?_, by funext x; simp⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hsum : subsetSum v (fun i ↦ e' (Fin.cast hkr_eq i)) = subsetSum (Fin.append u0 u1) e' := by
              unfold subsetSum
              rw [← Equiv.sum_comp (finCongr hkr_eq)]
              apply Finset.sum_congr rfl; intro i _
              rw [hx_eq i]
              rfl
            exact hsum.trans (Finset.mem_filter.mp he').2
        intro g
        rw [hv_rep g, tupleRep_append, Nat.cast_sum]
        calc ∑ e2 : Fin (6 * t + 1 + (r - 1) * s) → Bool, (tupleRep u0 (g - subsetSum u1 e2) : ℝ)
            ≤ ∑ _e2 : Fin (6 * t + 1 + (r - 1) * s) → Bool, M0 := Finset.sum_le_sum fun _ _ ↦ hv.1 _
          _ = (2 : ℝ) ^ (6 * t + 1 + (r - 1) * s) * M0 := by simp
      -- For every `w`, `excSet η' (r + 1) (eqv.symm (Fin.append v w))` equals `excSet η' (r + 1) (Fin.append v w)`!
      have hexc_eq : ∀ w : Fin s → G,
          (excSet η' (r + 1) (eqv.symm (Fin.append v w))).card =
          (excSet η' (r + 1) (Fin.append v w)).card := by
        intro w
        congr 1; ext g
        simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and, hkr1_eq]
        have hrep : tupleRep (eqv.symm (Fin.append v w)) g = tupleRep (Fin.append v w) g := by
          unfold tupleRep
          apply Finset.card_bij (fun e _ ↦ fun x : Fin (kr + s) ↦ e (Fin.cast hkr1_eq.symm x))
          · intro e he
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hsum : subsetSum (Fin.append v w) (fun x ↦ e (Fin.cast hkr1_eq.symm x)) =
                subsetSum (eqv.symm (Fin.append v w)) e := by
              unfold subsetSum
              rw [← Equiv.sum_comp (finCongr hkr1_eq)]
              apply Finset.sum_congr rfl; intro i _; simp [eqv]
            exact hsum.trans (Finset.mem_filter.mp he).2
          · intro e1 _ e2 _ h; funext i; simpa using congrFun h (Fin.cast hkr1_eq i)
          · intro e' he'
            refine ⟨fun i ↦ e' (Fin.cast hkr1_eq i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              by funext x; simp⟩
            have hsum : subsetSum (eqv.symm (Fin.append v w)) (fun i ↦ e' (Fin.cast hkr1_eq i)) =
                subsetSum (Fin.append v w) e' := by
              unfold subsetSum
              rw [← Equiv.sum_comp (finCongr hkr1_eq)]
              apply Finset.sum_congr rfl; intro i _; rfl
            exact hsum.trans (Finset.mem_filter.mp he').2
        rw [hrep]
      -- Deterministic bound: `2 * (excSet η' (r + 1) (Fin.append v w)).card ≤ ∑ g, hitCount*(hitCount - 1)`.
      let H := excSet η' r v
      have hdet_sum : ∀ w : Fin s → G,
          2 * (excSet η' (r + 1) (Fin.append v w)).card ≤
            ∑ g : G, hitCount H w g * (hitCount H w g - 1) := by
        intro w
        calc 2 * (excSet η' (r + 1) (Fin.append v w)).card
            = ∑ _g ∈ excSet η' (r + 1) (Fin.append v w), 2 := by simp [mul_comm]
          _ ≤ ∑ g ∈ excSet η' (r + 1) (Fin.append v w), hitCount H w g * (hitCount H w g - 1) := by
                apply Finset.sum_le_sum; intro g hg
                have h2 : 2 ≤ hitCount H w g :=
                  stage_deterministic hr1 hη'_pos hη'_lt hM0_ge hℓ_gt hs_pos hs_ge v w hv_ub g hg
                have : 1 ≤ hitCount H w g - 1 := by omega
                nlinarith
          _ ≤ ∑ g : G, hitCount H w g * (hitCount H w g - 1) :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      -- Apply Lemma 5 (`lemma5_exact`) and Markov!
      let badW := Finset.univ.filter fun w : Fin s → G ↦ ¬ GoodR1 (eqv.symm (Fin.append v w))
      let T1 : ℝ := (n : ℝ) * (2 : ℝ) ^ (ehB (r + 1)) / (2 : ℝ) ^ (ehA (r + 1) * t)
      have hT1_pos : (0 : ℝ) < T1 := by positivity
      have hL5 : (n : ℝ) * (∑ w : Fin s → G, ∑ g : G, ((hitCount H w g * (hitCount H w g - 1) : ℕ) : ℝ)) ≤
          (n : ℝ) ^ s * (H.card : ℝ) ^ 2 * (4 : ℝ) ^ s := by
        have h5 := lemma5_exact (G := G) H s
        have h5R : (n : ℝ) * (∑ w : Fin s → G, ∑ g : G, ((hitCount H w g * (hitCount H w g - 1) : ℕ) : ℝ)) =
            (n : ℝ) ^ s * (H.card : ℝ) ^ 2 * ((4 ^ s - 2 ^ s : ℕ) : ℝ) := by
          exact_mod_cast h5
        rw [h5R]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hle : 4 ^ s - 2 ^ s ≤ 4 ^ s := Nat.sub_le _ _
        exact_mod_cast hle
      have hmarkovW : (badW.card : ℝ) * (2 * T1) ≤
          ∑ w : Fin s → G, ∑ g : G, ((hitCount H w g * (hitCount H w g - 1) : ℕ) : ℝ) := by
        calc (badW.card : ℝ) * (2 * T1)
            = ∑ _w ∈ badW, (2 * T1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ badW, (2 * ((excSet η' (r + 1) (Fin.append v w)).card : ℝ)) := by
                apply Finset.sum_le_sum; intro w hw
                have hnot := (Finset.mem_filter.mp hw).2
                have hgt : T1 < ((excSet η' (r + 1) (Fin.append v w)).card : ℝ) := by
                  rw [← hexc_eq w]
                  by_contra hle; push Not at hle
                  exact hnot ⟨hE0_app w, hle⟩
                linarith
          _ ≤ ∑ w ∈ badW, ∑ g : G, ((hitCount H w g * (hitCount H w g - 1) : ℕ) : ℝ) := by
                apply Finset.sum_le_sum; intro w _
                exact_mod_cast hdet_sum w
          _ ≤ ∑ w : Fin s → G, ∑ g : G, ((hitCount H w g * (hitCount H w g - 1) : ℕ) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      -- Combine `hmarkovW`, `hL5`, `hv.2`, and `hs_ub`!
      have hcomb : (n : ℝ) * ((badW.card : ℝ) * (2 * T1)) ≤ (n : ℝ) ^ s * (H.card : ℝ) ^ 2 * (4 : ℝ) ^ s :=
        le_trans (mul_le_mul_of_nonneg_left hmarkovW hn_pos.le) hL5
      have h4s_ub : (4 : ℝ) ^ s ≤ (16 / η' ^ 2) * (2 : ℝ) ^ (2 * t) := by
        have h4eq : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h2t : ((2 : ℝ) ^ t) ^ 2 = (2 : ℝ) ^ (2 * t) := by rw [← pow_mul, mul_comm]
        rw [h4eq]
        calc ((2 : ℝ) ^ s) ^ 2
            ≤ ((4 / η') * (2 : ℝ) ^ t) ^ 2 := pow_le_pow_left₀ (by positivity) hs_ub 2
          _ = (16 / η' ^ 2) * (2 : ℝ) ^ (2 * t) := by rw [mul_pow, h2t]; ring
      have hH_sq : (H.card : ℝ) ^ 2 ≤ ((n : ℝ) * (2 : ℝ) ^ (ehB r) / (2 : ℝ) ^ (ehA r * t)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hv.2 2
      -- Exact exponent identity: `2 * ehA r = ehA (r + 1) + 3` and `ehB (r + 1) = 2 * ehB r + r + 3`.
      have hA_eq : 2 * (ehA r * t) = ehA (r + 1) * t + 3 * t := by
        have := ehA_succ r
        have : (ehA (r + 1) + 3) * t = 2 * ehA r * t := by rw [this]
        linarith
      have hB_eq : ehB (r + 1) = 2 * ehB r + r + 3 := ehB_succ hr1
      have hratio : ((n : ℝ) * (2 : ℝ) ^ (ehB r) / (2 : ℝ) ^ (ehA r * t)) ^ 2 *
          ((16 / η' ^ 2) * (2 : ℝ) ^ (2 * t)) =
          ((n : ℝ) * (2 * T1)) / (η' ^ 2 * (2 : ℝ) ^ (t + r)) := by
        dsimp only [T1]
        have h2A : ((2 : ℝ) ^ (ehA r * t)) ^ 2 = (2 : ℝ) ^ (ehA (r + 1) * t) * (2 : ℝ) ^ (3 * t) := by
          rw [← pow_mul, mul_comm _ 2, hA_eq, pow_add]
        have h2B : (2 : ℝ) ^ (ehB (r + 1)) = ((2 : ℝ) ^ (ehB r)) ^ 2 * (2 : ℝ) ^ r * 8 := by
          rw [hB_eq, pow_add, pow_add, ← pow_mul, mul_comm _ 2]; norm_num
        have h3t : (2 : ℝ) ^ (3 * t) = (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ t := by
          rw [← pow_add]; congr 1; omega
        have htr : (2 : ℝ) ^ (t + r) = (2 : ℝ) ^ t * (2 : ℝ) ^ r := pow_add _ _ _
        rw [div_pow, mul_pow, h2A, h2B, h3t, htr]
        field_simp [hn_pos.ne', hη'_pos.ne']
        ring
      have hboundW : (n : ℝ) * ((badW.card : ℝ) * (2 * T1)) ≤
          (n : ℝ) ^ s * (((n : ℝ) * (2 * T1)) / (η' ^ 2 * (2 : ℝ) ^ (t + r))) := by
        calc _ ≤ (n : ℝ) ^ s * (H.card : ℝ) ^ 2 * (4 : ℝ) ^ s := hcomb
          _ = (n : ℝ) ^ s * ((H.card : ℝ) ^ 2 * (4 : ℝ) ^ s) := by ring
          _ ≤ (n : ℝ) ^ s * (((n : ℝ) * (2 : ℝ) ^ (ehB r) / (2 : ℝ) ^ (ehA r * t)) ^ 2 *
                ((16 / η' ^ 2) * (2 : ℝ) ^ (2 * t))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hH_sq h4s_ub (by positivity) (by positivity))
                  (by positivity)
          _ = (n : ℝ) ^ s * (((n : ℝ) * (2 * T1)) / (η' ^ 2 * (2 : ℝ) ^ (t + r))) := by rw [hratio]
      have hpos_fac : (0 : ℝ) < (n : ℝ) * (2 * T1) := by positivity
      have hrew : (n : ℝ) * ((badW.card : ℝ) * (2 * T1)) = (badW.card : ℝ) * ((n : ℝ) * (2 * T1)) := by ring
      have hrew2 : (n : ℝ) ^ s * (((n : ℝ) * (2 * T1)) / (η' ^ 2 * (2 : ℝ) ^ (t + r))) =
          ((n : ℝ) ^ s / (η' ^ 2 * (2 : ℝ) ^ (t + r))) * ((n : ℝ) * (2 * T1)) := by ring
      rw [hrew, hrew2] at hboundW
      exact le_of_mul_le_mul_right hboundW hpos_fac
    -- Sum `hcard_eq` over `v` satisfying `GoodR v` vs `¬ GoodR v`!
    have htotal : ((Finset.univ.filter fun v : Fin kr1 → G ↦ ¬ GoodR1 v).card : ℝ) ≤
        ((Finset.univ.filter fun v : Fin kr → G ↦ ¬ GoodR v).card : ℝ) * (n : ℝ) ^ s +
        (n : ℝ) ^ kr * ((n : ℝ) ^ s / (η' ^ 2 * (2 : ℝ) ^ (t + r))) := by
      rw [hcard_eq, Nat.cast_sum]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin kr → G)) GoodR]
      have hpart_good : ∑ v ∈ Finset.univ.filter GoodR,
          ((Finset.univ.filter fun w : Fin s → G ↦ ¬ GoodR1 (eqv.symm (Fin.append v w))).card : ℝ) ≤
          (n : ℝ) ^ kr * ((n : ℝ) ^ s / (η' ^ 2 * (2 : ℝ) ^ (t + r))) := by
        calc _ ≤ ∑ _v ∈ Finset.univ.filter GoodR, ((n : ℝ) ^ s / (η' ^ 2 * (2 : ℝ) ^ (t + r))) :=
                Finset.sum_le_sum fun v hv ↦ hcond v (Finset.mem_filter.mp hv).2
          _ = ((Finset.univ.filter GoodR).card : ℝ) * ((n : ℝ) ^ s / (η' ^ 2 * (2 : ℝ) ^ (t + r))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ kr * ((n : ℝ) ^ s / (η' ^ 2 * (2 : ℝ) ^ (t + r))) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have hle : (Finset.univ.filter GoodR).card ≤ n ^ kr := by
                  calc _ ≤ (Finset.univ : Finset (Fin kr → G)).card := Finset.card_le_univ _
                    _ = n ^ kr := by simp [n]
                exact_mod_cast hle
      have hpart_bad : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ GoodR v),
          ((Finset.univ.filter fun w : Fin s → G ↦ ¬ GoodR1 (eqv.symm (Fin.append v w))).card : ℝ) ≤
          ((Finset.univ.filter fun v : Fin kr → G ↦ ¬ GoodR v).card : ℝ) * (n : ℝ) ^ s := by
        calc _ ≤ ∑ _v ∈ Finset.univ.filter (fun v ↦ ¬ GoodR v), (n : ℝ) ^ s := by
                apply Finset.sum_le_sum; intro v _
                have hle : (Finset.univ.filter fun w : Fin s → G ↦ ¬ GoodR1 (eqv.symm (Fin.append v w))).card ≤
                    n ^ s := by
                  calc _ ≤ (Finset.univ : Finset (Fin s → G)).card := Finset.card_le_univ _
                    _ = n ^ s := by simp [n]
                exact_mod_cast hle
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hdiv : ((Finset.univ.filter fun v : Fin kr1 → G ↦ ¬ GoodR1 v).card : ℝ) / (n : ℝ) ^ kr1 ≤
        ((Finset.univ.filter fun v : Fin kr → G ↦ ¬ GoodR v).card : ℝ) / (n : ℝ) ^ kr +
        1 / (η' ^ 2 * (2 : ℝ) ^ (t + r)) := by
      have hpow : (n : ℝ) ^ kr1 = (n : ℝ) ^ kr * (n : ℝ) ^ s := by rw [hkr1_eq, pow_add]
      rw [hpow, div_le_iff₀ (by positivity)]
      calc _ ≤ ((Finset.univ.filter fun v : Fin kr → G ↦ ¬ GoodR v).card : ℝ) * (n : ℝ) ^ s +
              (n : ℝ) ^ kr * ((n : ℝ) ^ s / (η' ^ 2 * (2 : ℝ) ^ (t + r))) := htotal
        _ = _ := by field_simp [hn_pos.ne']
    have hgeom : (2 - 1 / (2 : ℝ) ^ (r - 1)) / (η' ^ 2 * (2 : ℝ) ^ t) + 1 / (η' ^ 2 * (2 : ℝ) ^ (t + r)) =
        (2 - 1 / (2 : ℝ) ^ r) / (η' ^ 2 * (2 : ℝ) ^ t) := by
      have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hr1]
      rw [pow_add, h2r]
      field_simp [hη'_pos.ne']
      ring
    have hsub_eq : r + 1 - 1 = r := by omega
    have ih' : ((Finset.univ.filter fun v : Fin kr → G ↦ ¬ GoodR v).card : ℝ) / (n : ℝ) ^ kr ≤
        p0 + (2 - 1 / (2 : ℝ) ^ (r - 1)) / (η' ^ 2 * (2 : ℝ) ^ t) := ih hr1
    calc ((Finset.univ.filter fun v : Fin kr1 → G ↦ ¬ GoodR1 v).card : ℝ) / (n : ℝ) ^ kr1
        ≤ ((Finset.univ.filter fun v : Fin kr → G ↦ ¬ GoodR v).card : ℝ) / (n : ℝ) ^ kr +
            1 / (η' ^ 2 * (2 : ℝ) ^ (t + r)) := hdiv
      _ ≤ (p0 + (2 - 1 / (2 : ℝ) ^ (r - 1)) / (η' ^ 2 * (2 : ℝ) ^ t)) +
            1 / (η' ^ 2 * (2 : ℝ) ^ (t + r)) := by linarith [ih']
      _ = p0 + (2 - 1 / (2 : ℝ) ^ (r + 1 - 1)) / (η' ^ 2 * (2 : ℝ) ^ t) := by rw [hsub_eq]; linarith

end StageMachine

/-! ### Explicit parameter schedule `k(N)` and elementary analytic bounds -/

/-- Threshold `M_0(N) = 8 ^ (log N / log log N)`. -/
noncomputable def ehM0 (N : ℕ) : ℝ :=
  (8 : ℝ) ^ (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))

/-- Number of Erdős-Hall refinement stages `r_0(N) = ⌈log₂(log log N)⌉ + 2`. -/
noncomputable def ehR0 (N : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (Real.log (Real.log (N : ℝ)))) + 2

/-- Stage tolerance `η'(ε, N) = ε / (4 * r_0(N))`. -/
noncomputable def ehEta (ε : ℝ) (N : ℕ) : ℝ :=
  ε / (4 * (ehR0 N : ℝ))

/-- Parameter `t(N) = max 5 ⌈log₂(M_0(N))⌉`. -/
noncomputable def ehT (N : ℕ) : ℕ :=
  max 5 (Nat.ceil (Real.logb 2 (ehM0 N)))

/-- Parameter `s(ε, N) = ⌈log₂((1 / η') · M_0(N))⌉ + 1`. -/
noncomputable def ehS (ε : ℝ) (N : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 ((1 / ehEta ε N) * ehM0 N)) + 1

/-- Explicit Erdős-Hall sample size `k(ε, N) = ⌊log₂ N⌋ + 6 t + 1 + (r_0 - 1) s`. -/
noncomputable def ehK (ε : ℝ) (N : ℕ) : ℕ :=
  kStage (Nat.log 2 N) (ehT N) (ehS ε N) (ehR0 N)

lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rwa [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at this
  have h3 : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀ hpos).mpr (by linarith)
  have h4 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ hpos]
    nlinarith
  exact le_trans h3 h4

lemma one_add_pow_le_one_add_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {r : ℕ} (hr : 1 ≤ r) :
    (1 + ε / (4 * (r : ℝ))) ^ r ≤ 1 + ε := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h1 : 1 + ε / (4 * (r : ℝ)) ≤ Real.exp (ε / (4 * (r : ℝ))) := by
    linarith [Real.add_one_le_exp (ε / (4 * (r : ℝ)))]
  calc (1 + ε / (4 * (r : ℝ))) ^ r
      ≤ (Real.exp (ε / (4 * (r : ℝ)))) ^ r := pow_le_pow_left₀ (by positivity) h1 r
    _ = Real.exp ((r : ℝ) * (ε / (4 * (r : ℝ)))) := (Real.exp_nat_mul _ r).symm
    _ = Real.exp (ε / 4) := by congr 1; field_simp [hr_pos.ne']
    _ ≤ 1 + 2 * (ε / 4) := exp_le_one_add_two_mul (by linarith) (by linarith)
    _ ≤ 1 + ε := by linarith

lemma one_sub_eps_le_one_sub_pow {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {r : ℕ} (hr : 1 ≤ r) :
    1 - ε ≤ (1 - ε / (4 * (r : ℝ))) ^ r := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hge : (-2 : ℝ) ≤ -(ε / (4 * (r : ℝ))) := by
    have h1 : ε / (4 * (r : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hbern := one_add_mul_le_pow hge r
  have heq : 1 + (r : ℝ) * -(ε / (4 * (r : ℝ))) = 1 - ε / 4 := by
    field_simp [hr_pos.ne']; ring
  rw [heq] at hbern
  have hsub : 1 + -(ε / (4 * (r : ℝ))) = 1 - ε / (4 * (r : ℝ)) := by ring
  rw [hsub] at hbern
  linarith

lemma log2_bounds : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 3 / 4 := by
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  constructor
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have h4 : (Real.exp (3 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h27 : (16 : ℝ) < (Real.exp 1) ^ 3 := by
      have hsq : (2.71 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      have hcub : (2.71 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by nlinarith
      have hnum : (16 : ℝ) < (2.71 : ℝ) ^ 3 := by norm_num
      linarith
    have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (Real.exp_pos _).le hle 4
    linarith

lemma two_lt_log8 : (2 : ℝ) < Real.log 8 := by
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos 1]

lemma logb2_M0_eq {N : ℕ} (_hN : 16 ≤ N) :
    Real.logb 2 (ehM0 N) = 3 * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
  unfold ehM0 Real.logb
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [Real.log_rpow (by norm_num), h8, Real.log_pow]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  push_cast
  field_simp [hlog2]

lemma tendsto_log_log_atTop : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma tendsto_log_log_log_atTop :
    Tendsto (fun N : ℕ ↦ Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop

lemma tendsto_ehK_div_logb2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun N : ℕ ↦ (ehK ε N : ℝ) / Real.logb 2 (N : ℝ)) atTop (nhds 1) := by
  have hll := tendsto_log_log_atTop
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_atTop : Tendsto (fun N : ℕ ↦ Real.logb 2 (N : ℝ)) atTop atTop := by
    have : (fun N : ℕ ↦ Real.logb 2 (N : ℝ)) = fun N : ℕ ↦ Real.log (N : ℝ) / Real.log 2 := rfl
    rw [this]
    exact Filter.Tendsto.atTop_div_const hlog2_pos hl
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlll_div_ll : Tendsto (fun N : ℕ ↦ Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ)))
      atTop (nhds 0) := hlog_div.comp hll
  have hinv_ll : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hll
  have hinv_l : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.logb 2 (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogb_atTop
  have hlll_sq_div_l : Tendsto (fun N : ℕ ↦
      (Real.log (Real.log (Real.log (N : ℝ))) + 10) ^ 2 / Real.logb 2 (N : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (Real.log x + 10) ^ 2 / x) atTop (nhds 0) := by
      have hsq : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have hcon : Tendsto (fun x : ℝ ↦ (100 : ℝ) / x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hcomb := (hsq.add (hlog_div.const_mul 20)).add hcon
      simp only [add_zero, mul_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']; ring
    have hll_div_l : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (nhds 0) :=
      hlog_div.comp hl
    have hprod := (h1.comp hll).mul (hll_div_l.mul (tendsto_const_nhds (x := Real.log 2)))
    simp only [mul_zero, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hll.eventually_gt_atTop 1, hl.eventually_gt_atTop 1] with N hllN hlN
    dsimp only [Function.comp_apply] at hlN ⊢
    unfold Real.logb
    have hll_ne : Real.log (Real.log (N : ℝ)) ≠ 0 := by linarith
    have hl_ne : Real.log (N : ℝ) ≠ 0 := by linarith
    field_simp [hll_ne, hl_ne, hlog2_pos.ne']
  have hsmall_r0s : Tendsto (fun N : ℕ ↦
      ((6 * ehT N + 1 + (ehR0 N - 1) * ehS ε N : ℕ) : ℝ) / Real.logb 2 (N : ℝ)) atTop (nhds 0) := by
    let Cε : ℝ := Real.log (4 / ε)
    have hCε_pos : 0 < Cε := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
    let B : ℕ → ℝ := fun N ↦
      (40 + 20 * Real.log (Real.log (Real.log (N : ℝ)))) / Real.log (Real.log (N : ℝ)) +
      (40 + 10 * Cε) * (Real.log (Real.log (Real.log (N : ℝ))) + 10) ^ 2 / Real.logb 2 (N : ℝ)
    have hB0 : Tendsto B atTop (nhds 0) := by
      have hA : Tendsto (fun N : ℕ ↦ (40 + 20 * Real.log (Real.log (Real.log (N : ℝ)))) / Real.log (Real.log (N : ℝ)))
          atTop (nhds 0) := by
        have h1 := (hinv_ll.const_mul 40).add (hlll_div_ll.const_mul 20)
        simp only [mul_zero, add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [hll.eventually_gt_atTop 1] with N hllN
        have : Real.log (Real.log (N : ℝ)) ≠ 0 := by linarith
        field_simp [this]
      have hC := hlll_sq_div_l.const_mul (40 + 10 * Cε)
      simp only [mul_zero] at hC
      have hsum := hA.add hC
      simp only [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards with N
      dsimp only [B]; ring
    apply squeeze_zero'
    · filter_upwards [hlogb_atTop.eventually_gt_atTop 1] with N hN
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · filter_upwards [eventually_ge_atTop 100, hll.eventually_gt_atTop 4,
        tendsto_log_log_log_atTop.eventually_gt_atTop 1, hlogb_atTop.eventually_gt_atTop 1]
        with N hN100 hll4 hlll1 hlb1
      set L := Real.log (N : ℝ)
      set LL := Real.log L
      set LLL := Real.log LL
      have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hlb2 := log2_bounds
      have hR0_pos : 0 < ehR0 N := by unfold ehR0; omega
      have hR0_ub : (ehR0 N : ℝ) ≤ 2 * LLL + 3 := by
        unfold ehR0
        have hc : (Nat.ceil (Real.logb 2 LL) : ℝ) < Real.logb 2 LL + 1 :=
          Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by linarith))
        have hlogb_le : Real.logb 2 LL ≤ 2 * LLL := by
          unfold Real.logb
          rw [div_le_iff₀ hlog2_pos]
          nlinarith [hlb2.1]
        push_cast; linarith
      have hT_ub : (ehT N : ℝ) ≤ 3 * (L / LL) + 6 := by
        unfold ehT
        have hM : Real.logb 2 (ehM0 N) = 3 * (L / LL) := logb2_M0_eq (by omega)
        rw [hM]
        have hc : (Nat.ceil (3 * (L / LL)) : ℝ) < 3 * (L / LL) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hmax : ((max 5 (Nat.ceil (3 * (L / LL))) : ℕ) : ℝ) ≤ max 5 (3 * (L / LL) + 1) := by
          rw [Nat.cast_max]; exact max_le_max_left _ hc.le
        exact le_trans hmax (max_le (by linarith [show (0 : ℝ) ≤ L / LL by positivity]) (by linarith))
      have hS_ub : (ehS ε N : ℝ) ≤ 3 * (L / LL) + 2 * (Cε + LLL + 3) + 2 := by
        unfold ehS ehEta
        have h1 : (1 / (ε / (4 * (ehR0 N : ℝ)))) * ehM0 N = ((4 / ε) * (ehR0 N : ℝ)) * ehM0 N := by
          field_simp [hε0.ne']
        rw [h1]
        have hpos1 : 0 < (4 / ε) * (ehR0 N : ℝ) := by positivity
        have hpos2 : 0 < ehM0 N := Real.rpow_pos_of_pos (by norm_num) _
        have hlb_mul : Real.logb 2 (((4 / ε) * (ehR0 N : ℝ)) * ehM0 N) =
            Real.logb 2 ((4 / ε) * (ehR0 N : ℝ)) + 3 * (L / LL) := by
          rw [Real.logb_mul hpos1.ne' hpos2.ne', logb2_M0_eq (by omega)]
        have hlogR0 : Real.log (ehR0 N : ℝ) ≤ LLL + 3 := by
          have hle : (ehR0 N : ℝ) ≤ Real.exp (LLL + 3) := by
            have he3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
            have heL : LLL + 1 ≤ Real.exp LLL := by linarith [Real.add_one_le_exp LLL]
            have hexp2 : Real.exp (LLL + 3) = Real.exp LLL * Real.exp 3 := Real.exp_add _ _
            nlinarith
          exact (Real.log_le_iff_le_exp (by positivity)).mpr hle
        have hlb_part : Real.logb 2 ((4 / ε) * (ehR0 N : ℝ)) ≤ 2 * (Cε + LLL + 3) := by
          unfold Real.logb
          rw [Real.log_mul (by positivity) (by positivity)]
          rw [div_le_iff₀ hlog2_pos]
          nlinarith [hlb2.1]
        have hge1 : 1 ≤ ((4 / ε) * (ehR0 N : ℝ)) * ehM0 N := by
          have h4e : 1 ≤ 4 / ε := by rw [le_div_iff₀ hε0]; linarith
          have hr1 : (1 : ℝ) ≤ ehR0 N := by exact_mod_cast hR0_pos
          have hm1 : 1 ≤ ehM0 N := Real.one_le_rpow (by norm_num) (by positivity)
          nlinarith
        have harg_nn : 0 ≤ Real.logb 2 (((4 / ε) * (ehR0 N : ℝ)) * ehM0 N) :=
          Real.logb_nonneg (by norm_num) hge1
        have hc : (Nat.ceil (Real.logb 2 (((4 / ε) * (ehR0 N : ℝ)) * ehM0 N)) : ℝ) <
            Real.logb 2 (((4 / ε) * (ehR0 N : ℝ)) * ehM0 N) + 1 := Nat.ceil_lt_add_one harg_nn
        push_cast; linarith
      have hR0_sub : ((ehR0 N - 1 : ℕ) : ℝ) ≤ 2 * LLL + 2 := by
        rw [Nat.cast_sub hR0_pos, Nat.cast_one]; linarith
      have hnum : ((6 * ehT N + 1 + (ehR0 N - 1) * ehS ε N : ℕ) : ℝ) ≤
          (18 + 6 * (2 * LLL + 2)) * (L / LL) +
          (37 + (2 * LLL + 2) * (2 * Cε + 2 * LLL + 8)) := by
        push_cast
        have hprod : ((ehR0 N - 1 : ℕ) : ℝ) * (ehS ε N : ℝ) ≤
            (2 * LLL + 2) * (3 * (L / LL) + 2 * (Cε + LLL + 3) + 2) :=
          mul_le_mul hR0_sub hS_ub (Nat.cast_nonneg _) (by linarith)
        have hnn : (0 : ℝ) ≤ (2 * LLL + 2) * (L / LL) := by positivity
        linarith
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.logb 2 (N : ℝ))]
      have hB_mul : B N * Real.logb 2 (N : ℝ) =
          (40 + 20 * LLL) * (L / LL) / Real.log 2 + (40 + 10 * Cε) * (LLL + 10) ^ 2 := by
        dsimp only [B]
        have hlb_eq : Real.logb 2 (N : ℝ) = L / Real.log 2 := rfl
        have hlb_ne : Real.logb 2 (N : ℝ) ≠ 0 := by linarith
        rw [add_mul, div_mul_cancel₀ _ hlb_ne, hlb_eq]
        ring
      rw [hB_mul]
      have hpart1 : (18 + 6 * (2 * LLL + 2)) * (L / LL) ≤ (40 + 20 * LLL) * (L / LL) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        have h1 : (18 + 6 * (2 * LLL + 2)) * Real.log 2 ≤ 40 + 20 * LLL := by nlinarith [hlb2.2]
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ L / LL)
        linarith
      have hpart2 : 37 + (2 * LLL + 2) * (2 * Cε + 2 * LLL + 8) ≤ (40 + 10 * Cε) * (LLL + 10) ^ 2 := by
        have hdiff : (40 + 10 * Cε) * (LLL + 10) ^ 2 - (37 + (2 * LLL + 2) * (2 * Cε + 2 * LLL + 8)) =
            36 * LLL ^ 2 + 780 * LLL + 3947 + Cε * (10 * LLL ^ 2 + 196 * LLL + 996) := by ring
        have hpos : (0 : ℝ) ≤ 36 * LLL ^ 2 + 780 * LLL + 3947 + Cε * (10 * LLL ^ 2 + 196 * LLL + 996) := by
          positivity
        linarith
      linarith
    exact hB0
  -- Combine `Nat.log 2 N / Real.logb 2 N → 1` with `hsmall_r0s → 0`.
  have hlog_nat : Tendsto (fun N : ℕ ↦ (Nat.log 2 N : ℝ) / Real.logb 2 (N : ℝ)) atTop (nhds 1) := by
    have hlow : Tendsto (fun N : ℕ ↦ 1 - 1 / Real.logb 2 (N : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv_l
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 4, hlogb_atTop.eventually_gt_atTop 1] with N hN hlb1
      have hlt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) N
      have hlb_lt : Real.logb 2 (N : ℝ) < (Nat.log 2 N : ℝ) + 1 := by
        have h1 : Real.logb 2 (N : ℝ) < Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 N + 1)) :=
          Real.logb_lt_logb (by norm_num) (by positivity) hlt
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add, Nat.cast_one] at h1
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by linarith)]
      linarith
    · filter_upwards [eventually_ge_atTop 4, hlogb_atTop.eventually_gt_atTop 1] with N hN hlb1
      have hle : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have hlb_ge : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
        have h1 : Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact (div_le_one (by linarith)).mpr hlb_ge
  have hsum := hlog_nat.add hsmall_r0s
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards with N
  unfold ehK
  have hr0_pos : 1 ≤ ehR0 N := by unfold ehR0; omega
  obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' hr0_pos
  have hk_eq : kStage (Nat.log 2 N) (ehT N) (ehS ε N) (ehR0 N) =
      Nat.log 2 N + (6 * ehT N + 1 + (ehR0 N - 1) * ehS ε N) := by
    rw [hr']; simp only [kStage, Nat.add_sub_cancel]; ring
  rw [hk_eq]
  push_cast
  ring

/-- Lemma 3 asymptotic decay: `N * 2^(2^m) / M_0(N)^m → 0` for `m = ⌊log log N⌋₊`. -/
lemma tendsto_lemma3_error :
    Tendsto (fun N : ℕ ↦
      (N : ℝ) * (2 : ℝ) ^ (2 ^ ⌊Real.log (Real.log (N : ℝ))⌋₊) /
        (ehM0 N) ^ ⌊Real.log (Real.log (N : ℝ))⌋₊) atTop (nhds 0) := by
  have hll := tendsto_log_log_atTop
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlb2 := log2_bounds
  have hlog8 := two_lt_log8
  -- Show eventually bounded by `exp(- (1/2) * log N) = N^(-1/2) → 0`!
  have hdecay : Tendsto (fun N : ℕ ↦ Real.exp (- (Real.log (N : ℝ) / 2))) atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_div_const (by norm_num) hl)
  -- Helper: `(log N)^(3/4) / log N = (log N)^(-1/4) → 0`.
  have hpow_neg : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hl
  have hinv_ll : Tendsto (fun N : ℕ ↦ (3 : ℝ) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hll
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 100] with N hN
    have hMpos : 0 < ehM0 N := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  · filter_upwards [eventually_ge_atTop 100, hll.eventually_gt_atTop 4,
      hpow_neg.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hinv_ll.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with N hN hll4 hpow_sm hll_sm
    set L := Real.log (N : ℝ)
    set LL := Real.log L
    set m := ⌊LL⌋₊
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hm_le : (m : ℝ) ≤ LL := Nat.floor_le (by linarith)
    have hm_ge : LL - 1 ≤ (m : ℝ) := by linarith [Nat.lt_floor_add_one LL]
    -- Bound `2^m ≤ L^(3/4)`:
    have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have h2 : L ^ (3 / 4 : ℝ) = Real.exp ((3 / 4 : ℝ) * LL) := by
        rw [Real.rpow_def_of_pos hL_pos, mul_comm]
      rw [h1, h2]
      exact Real.exp_le_exp.mpr (by nlinarith [hlb2.2])
    have h22m : (2 : ℝ) ^ (2 ^ m) ≤ Real.exp (L ^ (3 / 4 : ℝ)) := by
      have h1 : (2 : ℝ) ^ (2 ^ m) = Real.exp (((2 ^ m : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h1]
      exact Real.exp_le_exp.mpr (by nlinarith [hlb2.2, show (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) by positivity])
    -- Bound `(ehM0 N)^m ≥ exp(2 * L - 3 * L / LL)`:
    have hM0_pow : Real.exp (2 * L - 3 * (L / LL)) ≤ (ehM0 N) ^ m := by
      unfold ehM0
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      have hlog8_le : Real.log 8 ≤ 3 := by
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [h8, Real.log_pow]; push_cast; linarith [hlb2.2]
      have hmul1 : Real.log 8 * (L / LL * (m : ℝ)) ≥ Real.log 8 * (L / LL * (LL - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
        exact mul_le_mul_of_nonneg_left hm_ge (by positivity)
      have hsimp : L / LL * (LL - 1) = L - L / LL := by
        have hLL_ne : LL ≠ 0 := by linarith
        field_simp [hLL_ne]
      rw [hsimp] at hmul1
      have hmul2 : 2 * L - 3 * (L / LL) ≤ Real.log 8 * (L - L / LL) := by
        have h1 : 2 * L ≤ Real.log 8 * L := mul_le_mul_of_nonneg_right hlog8.le hL_pos.le
        have h2 : Real.log 8 * (L / LL) ≤ 3 * (L / LL) :=
          mul_le_mul_of_nonneg_right hlog8_le (by positivity)
        linarith
      linarith
    -- Combine:
    have hL34 : L ^ (3 / 4 : ℝ) ≤ L / 4 := by
      have heq : L ^ (3 / 4 : ℝ) = L * L ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_one_add' hL_pos.le (by norm_num)]; norm_num
      rw [heq]
      have hsm : L ^ (-(1 / 4 : ℝ)) < 1 / 4 := hpow_sm
      nlinarith
    have h3LL : 3 * (L / LL) ≤ L / 4 := by
      have hsm : 3 / LL < 1 / 4 := hll_sm
      have : 3 * (L / LL) = L * (3 / LL) := by ring
      rw [this]; nlinarith
    have hN_exp : (N : ℝ) = Real.exp L := (Real.exp_log hN_pos).symm
    calc (N : ℝ) * (2 : ℝ) ^ (2 ^ m) / (ehM0 N) ^ m
        ≤ Real.exp L * Real.exp (L ^ (3 / 4 : ℝ)) / Real.exp (2 * L - 3 * (L / LL)) := by
            rw [← hN_exp]
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h22m hN_pos.le)
              (Real.exp_pos _) hM0_pow
      _ = Real.exp (L + L ^ (3 / 4 : ℝ) - (2 * L - 3 * (L / LL))) := by
            rw [← Real.exp_add, ← Real.exp_sub]
      _ ≤ Real.exp (-(L / 2)) := by
            apply Real.exp_le_exp.mpr; linarith
  exact hdecay

/-- Stage failure tail `2 / (η'^2 * 2^t) → 0` as `N → ∞`. -/
lemma tendsto_stage_error {ε : ℝ} (hε0 : 0 < ε) :
    Tendsto (fun N : ℕ ↦ 2 / ((ehEta ε N) ^ 2 * (2 : ℝ) ^ (ehT N))) atTop (nhds 0) := by
  have hll := tendsto_log_log_atTop
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlb2 := log2_bounds
  -- Since `2^(ehT N) ≥ ehM0 N = 8^(L / LL)` and `ehR0 N ≤ 2 * LLL + 3 ≤ 2 * LL + 3`,
  -- for large `N` we have `L / LL ≥ 2 * LL`, so `8^(L / LL) ≥ exp(4 * LL) = L^4`,
  -- while `(ehR0 N)^2 ≤ (3 * LL)^2 ≤ L^2`, so ratio `≤ 32 / (ε^2 * L^2) → 0`!
  have hL_div_LL2 : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ 2)
      atTop atTop := by
    have hinv : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ 2 / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    have hrec : Tendsto (fun x : ℝ ↦ ((Real.log x) ^ 2 / x)⁻¹) atTop atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv hpos)
    refine (hrec.comp hl).congr' ?_
    filter_upwards with N
    dsimp only [Function.comp_apply]
    rw [inv_div]
  have hdecay : Tendsto (fun N : ℕ ↦ (320 / ε ^ 2) / (Real.log (N : ℝ)) ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hl)
  refine squeeze_zero' ?_ ?_ hdecay
  · filter_upwards with N
    have hR0_pos : 0 < ehR0 N := by unfold ehR0; omega
    have hη_pos : 0 < ehEta ε N := by unfold ehEta; positivity
    positivity
  · filter_upwards [eventually_ge_atTop 100, hll.eventually_gt_atTop 4,
      hL_div_LL2.eventually_ge_atTop 2] with N hN hll4 hratio
    set L := Real.log (N : ℝ)
    set LL := Real.log L
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h2T_ge : ehM0 N ≤ (2 : ℝ) ^ (ehT N) := by
      unfold ehT
      have hM_pos : 0 < ehM0 N := Real.rpow_pos_of_pos (by norm_num) _
      have hceil : Real.logb 2 (ehM0 N) ≤ (Nat.ceil (Real.logb 2 (ehM0 N)) : ℝ) := Nat.le_ceil _
      have hle : Real.logb 2 (ehM0 N) ≤ ((max 5 (Nat.ceil (Real.logb 2 (ehM0 N))) : ℕ) : ℝ) :=
        le_trans hceil (by exact_mod_cast le_max_right 5 _)
      calc ehM0 N = (2 : ℝ) ^ (Real.logb 2 (ehM0 N)) := (Real.rpow_logb (by norm_num) (by norm_num) hM_pos).symm
        _ ≤ (2 : ℝ) ^ (((max 5 (Nat.ceil (Real.logb 2 (ehM0 N))) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
        _ = (2 : ℝ) ^ (max 5 (Nat.ceil (Real.logb 2 (ehM0 N)))) := Real.rpow_natCast _ _
    have hM0_ge_L4 : L ^ 4 ≤ ehM0 N := by
      unfold ehM0
      have hL4_eq : L ^ 4 = Real.exp (4 * LL) := by
        have h : Real.exp ((4 : ℕ) * LL) = (Real.exp LL) ^ 4 := Real.exp_nat_mul LL 4
        rw [Real.exp_log hL_pos] at h
        simpa using h.symm
      rw [hL4_eq, Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      have h2LL : 2 * LL ≤ L / LL := by
        have : 2 * LL ^ 2 ≤ L := (le_div_iff₀ (by positivity)).mp hratio
        rw [le_div_iff₀ (by linarith)]; nlinarith
      nlinarith [two_lt_log8]
    have hR0_le : (ehR0 N : ℝ) ≤ 3 * L := by
      unfold ehR0
      have hlogb : Real.logb 2 LL ≤ 2 * LL := by
        unfold Real.logb
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        have h1 : Real.log LL ≤ LL := by linarith [Real.add_one_le_exp (Real.log LL), Real.exp_log (by linarith : 0 < LL)]
        nlinarith [hlb2.1]
      have hLL_le : LL ≤ L := by linarith [Real.add_one_le_exp LL, Real.exp_log hL_pos]
      have hc : (Nat.ceil (Real.logb 2 LL) : ℝ) < Real.logb 2 LL + 1 :=
        Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by linarith))
      have hL_ge : 4 ≤ L := by
        have : Real.exp 4 ≤ L := by rw [← Real.exp_log hL_pos]; exact Real.exp_le_exp.mpr hll4.le
        have : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
        linarith
      push_cast; linarith
    have hR0_sq : (ehR0 N : ℝ) ^ 2 ≤ 10 * L ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hR0_le 2
      nlinarith
    have hη_eq : 2 / ((ehEta ε N) ^ 2 * (2 : ℝ) ^ (ehT N)) =
        (32 * (ehR0 N : ℝ) ^ 2 / ε ^ 2) / (2 : ℝ) ^ (ehT N) := by
      unfold ehEta
      have hR0_pos : (0 : ℝ) < (ehR0 N : ℝ) := by unfold ehR0; positivity
      field_simp [hε0.ne', hR0_pos.ne']
      ring
    rw [hη_eq]
    calc (32 * (ehR0 N : ℝ) ^ 2 / ε ^ 2) / (2 : ℝ) ^ (ehT N)
        ≤ (32 * (10 * L ^ 2) / ε ^ 2) / L ^ 4 := by
            apply div_le_div₀ (by positivity) _ (by positivity) (le_trans hM0_ge_L4 h2T_ge)
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith
      _ = (320 / ε ^ 2) / L ^ 2 := by field_simp [hL_pos.ne', hε0.ne']; ring

/-! ### Main Theorem: Erdős Problem #1179 (`JSP-000984`) -/

/-- **Erdős Problem #1179 (`JSP-000984`, Erdős and Hall 1976):**
For every `0 < ε < 1`, there exists `k : ℕ → ℕ` with `k(N) / log₂ N → 1` such that along every
sequence of finite abelian groups `G i` with `|G i| → ∞`, the probability that a uniformly random
`k(|G i|)`-element subset of `G i` is `ε`-balanced tends to `1`. -/
theorem erdos_1179 : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k : ℕ → ℕ,
    Tendsto (fun N : ℕ ↦ (k N : ℝ) / Real.logb 2 N) atTop (nhds 1) ∧
      ∀ (G : ℕ → Type) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)],
        Tendsto (fun i ↦ Fintype.card (G i)) atTop atTop →
          Tendsto (fun i ↦ successProbability (G i) ε (k (Fintype.card (G i)))) atTop
            (nhds 1) := by
  intro ε hε0 hε1
  refine ⟨ehK ε, tendsto_ehK_div_logb2 hε0 hε1, ?_⟩
  intro G _ _ hcard_atTop
  have hll := tendsto_log_log_atTop
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlb2 := log2_bounds
  -- Show `ehK ε N ^ 2 / N → 0` (for the with-replacement to without-replacement bridge!).
  have hk_sq_div : Tendsto (fun N : ℕ ↦ ((ehK ε N : ℝ) ^ 2) / (N : ℝ)) atTop (nhds 0) := by
    have hlog_sq_real : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hlog_sq : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) atTop (nhds 0) :=
      hlog_sq_real.comp tendsto_natCast_atTop_atTop
    have hconst := hlog_sq.const_mul (16 : ℝ)
    simp only [mul_zero] at hconst
    apply squeeze_zero'
    · filter_upwards with N; positivity
    · filter_upwards [eventually_ge_atTop 4,
        (tendsto_ehK_div_logb2 hε0 hε1).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))]
        with N hN hk2
      have hlb_pos : 0 < Real.logb 2 (N : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
      have hk_le : (ehK ε N : ℝ) ≤ 2 * Real.logb 2 (N : ℝ) := (div_lt_iff₀ hlb_pos).mp hk2 |>.le
      have hlb_le : Real.logb 2 (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        unfold Real.logb
        rw [div_le_iff₀ hlog2_pos]
        have hL_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        nlinarith [hlb2.1]
      have hk_le4 : (ehK ε N : ℝ) ≤ 4 * Real.log (N : ℝ) := by linarith
      have hsq : (ehK ε N : ℝ) ^ 2 ≤ 16 * (Real.log (N : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le4 2
        linarith
      calc (ehK ε N : ℝ) ^ 2 / (N : ℝ)
          ≤ (16 * (Real.log (N : ℝ)) ^ 2) / (N : ℝ) :=
            div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)
        _ = 16 * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by ring
    exact hconst
  -- Combined failure bound `F(N) := 2 * (err_lemma3(N) + err_stage(N))` tends to `0`.
  let F : ℕ → ℝ := fun N ↦
    2 * ((N : ℝ) * (2 : ℝ) ^ (2 ^ ⌊Real.log (Real.log (N : ℝ))⌋₊) /
          (ehM0 N) ^ ⌊Real.log (Real.log (N : ℝ))⌋₊ +
         2 / ((ehEta ε N) ^ 2 * (2 : ℝ) ^ (ehT N)))
  have hF0 : Tendsto F atTop (nhds 0) := by
    have hsum := tendsto_lemma3_error.add (tendsto_stage_error hε0)
    simpa [F] using hsum.const_mul 2
  -- Show `1 - successProbability (G i) ε (ehK ε (card (G i))) ≤ F (card (G i))` eventually!
  have hprob_ev : ∀ᶠ N : ℕ in atTop,
      ∀ (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H = N →
        1 - successProbability H ε (ehK ε N) ≤ F N := by
    filter_upwards [eventually_ge_atTop 1000, hll.eventually_gt_atTop 4,
      hk_sq_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (tendsto_ehK_div_logb2 hε0 hε1).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))]
      with N hN1000 hll4 hk_sq_half hk_lt2
    intro H _ _ hcard
    have _ : Nonempty H := Fintype.card_pos_iff.mp (by omega)
    set L := Real.log (N : ℝ)
    set LL := Real.log L
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    -- Verify all finite hypotheses of `erdos_hall_stages`!
    set ℓ := Nat.log 2 N
    set M0 := ehM0 N
    set r0 := ehR0 N
    set η' := ehEta ε N
    set t := ehT N
    set s := ehS ε N
    have hℓ_le : 2 ^ ℓ ≤ Fintype.card H := by rw [hcard]; exact Nat.pow_log_le_self 2 (by omega)
    have hℓ_gt : Fintype.card H < 2 ^ (ℓ + 1) := by rw [hcard]; exact Nat.lt_pow_succ_log_self (by omega) N
    have hr0_ge2 : 2 ≤ r0 := by unfold r0 ehR0; omega
    have hr0_ge1 : 1 ≤ r0 := by omega
    have hη'_pos : 0 < η' := by unfold η' ehEta; positivity
    have hη'_lt : η' < 1 := by
      unfold η' ehEta
      rw [div_lt_one (by positivity)]
      have : (2 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr0_ge2
      linarith
    have hM0_ge : 1 ≤ M0 := Real.one_le_rpow (by norm_num) (by positivity)
    have hM0_pos : 0 < M0 := by linarith
    have ht_ge5 : 5 ≤ t := le_max_left 5 _
    have ht_ge : M0 ≤ (2 : ℝ) ^ t := by
      unfold t ehT
      have h1 : Real.logb 2 M0 ≤ ((max 5 (Nat.ceil (Real.logb 2 M0)) : ℕ) : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 5 _)
      calc M0 = (2 : ℝ) ^ (Real.logb 2 M0) := (Real.rpow_logb (by norm_num) (by norm_num) hM0_pos).symm
        _ ≤ (2 : ℝ) ^ (((max 5 (Nat.ceil (Real.logb 2 M0)) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = (2 : ℝ) ^ (max 5 (Nat.ceil (Real.logb 2 M0))) := Real.rpow_natCast _ _
    have hs_pos : 1 ≤ s := by unfold s ehS; omega
    have h1ηM_ge : 1 ≤ (1 / η') * M0 := by
      have : 1 ≤ 1 / η' := (one_le_div hη'_pos).mpr hη'_lt.le
      nlinarith
    have hs_ge : (1 / η') * M0 ≤ (2 : ℝ) ^ (s - 1) := by
      unfold s ehS
      simp only [Nat.add_sub_cancel]
      have hceil : Real.logb 2 ((1 / η') * M0) ≤ (Nat.ceil (Real.logb 2 ((1 / η') * M0)) : ℝ) :=
        Nat.le_ceil _
      calc (1 / η') * M0
          = (2 : ℝ) ^ (Real.logb 2 ((1 / η') * M0)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
        _ ≤ (2 : ℝ) ^ ((Nat.ceil (Real.logb 2 ((1 / η') * M0)) : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
        _ = (2 : ℝ) ^ (Nat.ceil (Real.logb 2 ((1 / η') * M0))) := Real.rpow_natCast _ _
    have hs_ub : (2 : ℝ) ^ s ≤ (4 / η') * (2 : ℝ) ^ t := by
      unfold s ehS
      have harg_nn : 0 ≤ Real.logb 2 ((1 / η') * M0) := Real.logb_nonneg (by norm_num) h1ηM_ge
      have hc : (Nat.ceil (Real.logb 2 ((1 / η') * M0)) : ℝ) < Real.logb 2 ((1 / η') * M0) + 1 :=
        Nat.ceil_lt_add_one harg_nn
      have h2c : (2 : ℝ) ^ (Nat.ceil (Real.logb 2 ((1 / η') * M0))) ≤ 2 * ((1 / η') * M0) := by
        calc (2 : ℝ) ^ (Nat.ceil (Real.logb 2 ((1 / η') * M0)))
            = (2 : ℝ) ^ ((Nat.ceil (Real.logb 2 ((1 / η') * M0)) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (2 : ℝ) ^ (Real.logb 2 ((1 / η') * M0) + 1) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hc.le
          _ = (2 : ℝ) ^ (Real.logb 2 ((1 / η') * M0)) * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
          _ = 2 * ((1 / η') * M0) := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]; ring
      rw [pow_succ]
      calc (2 : ℝ) ^ (Nat.ceil (Real.logb 2 ((1 / η') * M0))) * 2
          ≤ (2 * ((1 / η') * M0)) * 2 := by linarith
        _ = (4 / η') * M0 := by ring
        _ ≤ (4 / η') * (2 : ℝ) ^ t := mul_le_mul_of_nonneg_left ht_ge (by positivity)
    -- Apply `erdos_hall_stages` at `r = r0`!
    have hstages := erdos_hall_stages (G := H) hη'_pos hη'_lt hM0_ge hℓ_gt hs_pos hs_ge hs_ub r0 hr0_ge1
    -- Show that on `Good`, `(excSet η' r0 v).card < 1`, hence `excSet = ∅`, hence `IsBalancedTuple ε v`!
    have hthresh_lt1 : (N : ℝ) * (2 : ℝ) ^ (ehB r0) / (2 : ℝ) ^ (ehA r0 * t) < 1 := by
      rw [div_lt_one (by positivity)]
      -- Show `ehA r0 * t ≥ ehB r0 + 2^(r0 - 1) * t` and `2^(r0 - 1) * t ≥ 6 * L > 2 * logb 2 N`!
      have hB_le : ehB r0 ≤ 5 * 2 ^ (r0 - 1) := ehB_le r0 hr0_ge1
      have hA_eq : ehA r0 * t = 2 ^ (r0 - 1) * (2 * t) + 3 * t := by
        unfold ehA
        have h2r : 2 ^ r0 = 2 * 2 ^ (r0 - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr0_ge1]
        rw [h2r]; ring
      have hexp_ge : ehB r0 + 2 ^ (r0 - 1) * t ≤ ehA r0 * t := by
        have h5 : 5 * 2 ^ (r0 - 1) ≤ t * 2 ^ (r0 - 1) := Nat.mul_le_mul_right _ ht_ge5
        nlinarith
      have h2r0_ge : 2 * LL ≤ ((2 ^ (r0 - 1) : ℕ) : ℝ) := by
        unfold r0 ehR0
        have hsub : Nat.ceil (Real.logb 2 LL) + 2 - 1 = Nat.ceil (Real.logb 2 LL) + 1 := by omega
        rw [hsub, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        have hceil : Real.logb 2 LL ≤ (Nat.ceil (Real.logb 2 LL) : ℝ) := Nat.le_ceil _
        have h2c : LL ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 LL)) := by
          calc LL = (2 : ℝ) ^ (Real.logb 2 LL) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
            _ ≤ (2 : ℝ) ^ ((Nat.ceil (Real.logb 2 LL) : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
            _ = (2 : ℝ) ^ (Nat.ceil (Real.logb 2 LL)) := Real.rpow_natCast _ _
        linarith
      have ht_ge_lb : 3 * (L / LL) ≤ (t : ℝ) := by
        unfold t ehT
        have hM : Real.logb 2 M0 = 3 * (L / LL) := logb2_M0_eq (by omega)
        rw [← hM]
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 5 _)
      have hprod_ge : 6 * L ≤ ((2 ^ (r0 - 1) * t : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        have hLL_ne : LL ≠ 0 := by linarith
        calc 6 * L = (2 * LL) * (3 * (L / LL)) := by field_simp [hLL_ne]; ring
          _ ≤ ((2 ^ (r0 - 1) : ℕ) : ℝ) * (t : ℝ) :=
              mul_le_mul h2r0_ge ht_ge_lb (by positivity) (by positivity)
      have hN_lt_pow : (N : ℝ) < (2 : ℝ) ^ (2 ^ (r0 - 1) * t) := by
        have h1 : (N : ℝ) = Real.exp L := (Real.exp_log hN_pos).symm
        have h2 : (2 : ℝ) ^ (2 ^ (r0 - 1) * t) = Real.exp (((2 ^ (r0 - 1) * t : ℕ) : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [h1, h2]
        exact Real.exp_lt_exp.mpr (by nlinarith [hlb2.1])
      calc (N : ℝ) * (2 : ℝ) ^ (ehB r0)
          < (2 : ℝ) ^ (2 ^ (r0 - 1) * t) * (2 : ℝ) ^ (ehB r0) :=
              mul_lt_mul_of_pos_right hN_lt_pow (by positivity)
        _ = (2 : ℝ) ^ (ehB r0 + 2 ^ (r0 - 1) * t) := by rw [pow_add, mul_comm]
        _ ≤ (2 : ℝ) ^ (ehA r0 * t) := pow_le_pow_right₀ (by norm_num) hexp_ge
    -- Show every tuple in `¬ IsBalancedTuple ε` is also in `¬ Good`!
    have hbad_sub : (Finset.univ.filter fun v : Fin (ehK ε N) → H ↦ ¬ IsBalancedTuple ε v) ⊆
        (Finset.univ.filter fun v : Fin (ehK ε N) → H ↦
          ¬ ((∀ g : H, (tupleRep (PrefixCast (le_kStage r0) v) g : ℝ) ≤ M0) ∧
             ((excSet η' r0 v).card : ℝ) ≤ (Fintype.card H : ℝ) * (2 : ℝ) ^ (ehB r0) / (2 : ℝ) ^ (ehA r0 * t))) := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hgood ↦ (Finset.mem_filter.mp hv).2 ?_⟩
      have hlt1 : ((excSet η' r0 v).card : ℝ) < 1 := lt_of_le_of_lt hgood.2 (by rwa [hcard])
      have hzero : (excSet η' r0 v).card = 0 := by
        have : (excSet η' r0 v).card < 1 := by exact_mod_cast hlt1
        omega
      intro g
      have hnot_exc : g ∉ excSet η' r0 v := by
        rw [Finset.card_eq_zero.mp hzero]; exact Finset.notMem_empty g
      have hband : (1 - η') ^ r0 * ((2 : ℝ) ^ (ehK ε N) / (Fintype.card H : ℝ)) ≤ (tupleRep v g : ℝ) ∧
          (tupleRep v g : ℝ) ≤ (1 + η') ^ r0 * ((2 : ℝ) ^ (ehK ε N) / (Fintype.card H : ℝ)) := by
        simpa [excSet] using hnot_exc
      have hmean_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (ehK ε N) / (Fintype.card H : ℝ) := by positivity
      have hlo := one_sub_eps_le_one_sub_pow hε0 hε1 hr0_ge1
      have hhi := one_add_pow_le_one_add_eps hε0 hε1 hr0_ge1
      have hlow_g : (1 - ε) * ((2 : ℝ) ^ (ehK ε N) / (Fintype.card H : ℝ)) ≤ (tupleRep v g : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hlo hmean_nn) hband.1
      have hhi_g : (tupleRep v g : ℝ) ≤ (1 + ε) * ((2 : ℝ) ^ (ehK ε N) / (Fintype.card H : ℝ)) :=
        le_trans hband.2 (mul_le_mul_of_nonneg_right hhi hmean_nn)
      rw [abs_sub_le_iff]
      constructor <;> linarith
    -- Bound `p0` via Lemma 3 (`lemma3_markov`)!
    have hp0_le : ((Finset.univ.filter fun u : Fin ℓ → H ↦
          ¬ ∀ g : H, (tupleRep u g : ℝ) ≤ M0).card : ℝ) / (N : ℝ) ^ ℓ ≤
        (N : ℝ) * (2 : ℝ) ^ (2 ^ ⌊LL⌋₊) / M0 ^ ⌊LL⌋₊ := by
      have hfilt_eq : (Finset.univ.filter fun u : Fin ℓ → H ↦ ¬ ∀ g : H, (tupleRep u g : ℝ) ≤ M0) =
          (Finset.univ.filter fun u : Fin ℓ → H ↦ ∃ g : H, M0 < (tupleRep u g : ℝ)) := by
        ext u; simp [not_le]
      rw [hfilt_eq]
      have h3 := lemma3_markov (G := H) hℓ_le ⌊LL⌋₊ hM0_pos
      rw [hcard] at h3
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ ℓ)]
      calc _ ≤ (N : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (2 ^ ⌊LL⌋₊) / M0 ^ ⌊LL⌋₊ := h3
        _ = (N : ℝ) * (2 : ℝ) ^ (2 ^ ⌊LL⌋₊) / M0 ^ ⌊LL⌋₊ * (N : ℝ) ^ ℓ := by
            rw [pow_succ]; ring
    -- Combine with the without-replacement bridge (`one_sub_successProbability_le`)!
    have hk_le_N : ehK ε N ≤ Fintype.card H := by
      rw [hcard]
      have h1 : ((ehK ε N : ℝ) ^ 2) < (N : ℝ) / 2 := by
        have := (div_lt_iff₀ hN_pos).mp hk_sq_half
        linarith
      have h2 : (ehK ε N : ℝ) ≤ (N : ℝ) := by
        by_contra hgt; push Not at hgt
        have : (N : ℝ) ^ 2 < (ehK ε N : ℝ) ^ 2 := by nlinarith
        have : (N : ℝ) / 2 < (N : ℝ) ^ 2 := by nlinarith [show (1000 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1000]
        linarith
      exact_mod_cast h2
    have hdesc_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (ehK ε N) ≤ (Nat.descFactorial N (ehK ε N) : ℝ) := by
      have hk_le_N' : ehK ε N ≤ N := le_of_le_of_eq hk_le_N hcard
      have hd := descFactorial_div_pow_ge N (ehK ε N) (by omega) hk_le_N'
      have h1 : (1 / 2 : ℝ) ≤ (Nat.descFactorial N (ehK ε N) : ℝ) / (N : ℝ) ^ (ehK ε N) := by linarith
      exact (le_div_iff₀ (by positivity)).mp h1
    have hbridge := one_sub_successProbability_le (G := H) (k := ehK ε N) hk_le_N ε
    rw [hcard] at hbridge hstages
    have hbad_frac : ((Finset.univ.filter fun v : Fin (ehK ε N) → H ↦ ¬ IsBalancedTuple ε v).card : ℝ) /
        (N : ℝ) ^ (ehK ε N) ≤
        (N : ℝ) * (2 : ℝ) ^ (2 ^ ⌊LL⌋₊) / M0 ^ ⌊LL⌋₊ + 2 / (η' ^ 2 * (2 : ℝ) ^ t) := by
      have h1 : ((Finset.univ.filter fun v : Fin (ehK ε N) → H ↦ ¬ IsBalancedTuple ε v).card : ℝ) /
          (N : ℝ) ^ (ehK ε N) ≤
          ((Finset.univ.filter fun u : Fin ℓ → H ↦ ¬ ∀ g : H, (tupleRep u g : ℝ) ≤ M0).card : ℝ) / (N : ℝ) ^ ℓ +
          (2 - 1 / (2 : ℝ) ^ (r0 - 1)) / (η' ^ 2 * (2 : ℝ) ^ t) := by
        calc _ ≤ ((Finset.univ.filter fun v : Fin (ehK ε N) → H ↦
                ¬ ((∀ g : H, (tupleRep (PrefixCast (le_kStage r0) v) g : ℝ) ≤ M0) ∧
                   ((excSet η' r0 v).card : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (ehB r0) / (2 : ℝ) ^ (ehA r0 * t))).card : ℝ) /
              (N : ℝ) ^ (ehK ε N) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                have := Finset.card_le_card hbad_sub
                rw [hcard] at this
                exact_mod_cast this
          _ ≤ _ := hstages
      have h2 : (2 - 1 / (2 : ℝ) ^ (r0 - 1)) / (η' ^ 2 * (2 : ℝ) ^ t) ≤ 2 / (η' ^ 2 * (2 : ℝ) ^ t) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (r0 - 1) := by positivity
        linarith
      linarith
    have hdesc_pos : (0 : ℝ) < (Nat.descFactorial N (ehK ε N) : ℝ) := by
      have : (0 : ℝ) < (1 / 2 : ℝ) * (N : ℝ) ^ (ehK ε N) := by positivity
      linarith
    calc 1 - successProbability H ε (ehK ε N)
        ≤ ((Finset.univ.filter fun v : Fin (ehK ε N) → H ↦ ¬ IsBalancedTuple ε v).card : ℝ) /
            (Nat.descFactorial N (ehK ε N) : ℝ) := hbridge
      _ ≤ ((Finset.univ.filter fun v : Fin (ehK ε N) → H ↦ ¬ IsBalancedTuple ε v).card : ℝ) /
            ((1 / 2 : ℝ) * (N : ℝ) ^ (ehK ε N)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdesc_ge
      _ = 2 * (((Finset.univ.filter fun v : Fin (ehK ε N) → H ↦ ¬ IsBalancedTuple ε v).card : ℝ) /
            (N : ℝ) ^ (ehK ε N)) := by ring
      _ ≤ F N := by dsimp only [F]; linarith
  -- Conclude `successProbability (G i) ε (ehK ε (card (G i))) → 1` by squeeze!
  have hlow_t : Tendsto (fun i ↦ 1 - F (Fintype.card (G i))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hF0.comp hcard_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds ?_ ?_
  · filter_upwards [hcard_atTop.eventually hprob_ev] with i hi
    have h1 := hi (G i) rfl
    linarith
  · filter_upwards with i
    unfold successProbability
    by_cases h0 : ((Finset.univ : Finset (G i)).powersetCard (ehK ε (Fintype.card (G i)))).card = 0
    · simp [h0]
    · have hpos : (0 : ℝ) < (((Finset.univ : Finset (G i)).powersetCard (ehK ε (Fintype.card (G i)))).card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      rw [div_le_one hpos]
      exact_mod_cast Finset.card_filter_le _ _

end JSP000984

