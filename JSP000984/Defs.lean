import Mathlib

open Filter Finset BigOperators

namespace JSP000984

/-! ### Canonical problem statement definitions (matching FormalConjectures / Erdős #1179) -/

variable {G : Type*} [AddCommGroup G] [Fintype G]

open scoped Classical in
/-- $F_A(g) = \#\{ S \subseteq A : g = \sum_{x \in S} x \}$. -/
noncomputable def repCount (A : Finset G) (g : G) : ℕ :=
  (A.powerset.filter fun S ↦ ∑ x ∈ S, x = g).card

/-- `A` is `ε`-balanced: $|F_A(g) - 2^{|A|}/N| \le \varepsilon \cdot 2^{|A|}/N$ for all `g`. -/
def IsBalanced (ε : ℝ) (A : Finset G) : Prop :=
  ∀ g : G, |(repCount A g : ℝ) - 2 ^ A.card / Fintype.card G| ≤
    ε * (2 ^ A.card / Fintype.card G)

open scoped Classical in
/-- The probability that a uniformly random `k`-element subset of `G` is `ε`-balanced. -/
noncomputable def successProbability (G : Type*) [AddCommGroup G] [Fintype G] (ε : ℝ) (k : ℕ) :
    ℝ :=
  (((univ : Finset G).powersetCard k).filter (IsBalanced ε)).card /
    ((univ : Finset G).powersetCard k).card

/-! ### Trivial lower bound (`erdos_1179.variants.lower_bound`) -/

lemma sum_repCount (A : Finset G) : ∑ g : G, repCount A g = 2 ^ A.card := by
  classical
  unfold repCount
  rw [← Finset.card_biUnion]
  · have hunion : Finset.univ.biUnion (fun g : G ↦ A.powerset.filter fun S ↦ ∑ x ∈ S, x = g) =
        A.powerset := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_powerset]
      exact ⟨fun ⟨_, hS, _⟩ ↦ hS, fun hS ↦ ⟨∑ x ∈ S, x, hS, rfl⟩⟩
    rw [hunion, Finset.card_powerset]
  · intro g1 _ g2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- An `ε`-balanced set `A` with `0 < ε < 1` must satisfy `|G| ≤ 2 ^ |A|`. -/
theorem erdos_1179_lower_bound : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ A : Finset G, IsBalanced ε A → Fintype.card G ≤ 2 ^ A.card := by
  intro ε _ hε1 A hbal
  have hpos : ∀ g : G, 1 ≤ repCount A g := by
    intro g
    have hcard_pos : (0 : ℝ) < Fintype.card G := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨g⟩
    have hmean_pos : (0 : ℝ) < (2 : ℝ) ^ A.card / Fintype.card G := by positivity
    have hg := (abs_sub_le_iff.mp (hbal g)).2
    have hr_pos : (0 : ℝ) < (repCount A g : ℝ) := by nlinarith
    have hr_nat : 0 < repCount A g := by exact_mod_cast hr_pos
    omega
  calc Fintype.card G
      = ∑ _g : G, 1 := by simp
    _ ≤ ∑ g : G, repCount A g := Finset.sum_le_sum fun g _ ↦ hpos g
    _ = 2 ^ A.card := sum_repCount A

/-! ### With-replacement tuple representations and convolution -/

/-- Signed subset-sum evaluation of `v : Fin k → G` along `e : Fin k → Bool`. -/
def subsetSum {k : ℕ} (v : Fin k → G) (e : Fin k → Bool) : G :=
  ∑ i : Fin k, if e i then v i else 0

open scoped Classical in
/-- Number of `{0,1}`-vectors `e : Fin k → Bool` with `∑ i, e_i v_i = g`. -/
noncomputable def tupleRep {k : ℕ} (v : Fin k → G) (g : G) : ℕ :=
  (Finset.univ.filter fun e : Fin k → Bool ↦ subsetSum v e = g).card

/-- `v : Fin k → G` is `ε`-balanced if every `g ∈ G` has `tupleRep v g` within `ε` of `2^k / n`. -/
def IsBalancedTuple {k : ℕ} (ε : ℝ) (v : Fin k → G) : Prop :=
  ∀ g : G, |(tupleRep v g : ℝ) - 2 ^ k / Fintype.card G| ≤
    ε * (2 ^ k / Fintype.card G)

lemma sum_tupleRep {k : ℕ} (v : Fin k → G) : ∑ g : G, tupleRep v g = 2 ^ k := by
  classical
  unfold tupleRep
  rw [← Finset.card_biUnion]
  · have hunion : Finset.univ.biUnion
        (fun g : G ↦ Finset.univ.filter fun e : Fin k → Bool ↦ subsetSum v e = g) =
        Finset.univ := by
      ext e
      simp
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · intro g1 _ g2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

omit [Fintype G] in
lemma subsetSum_append {k s : ℕ} (v : Fin k → G) (w : Fin s → G)
    (e1 : Fin k → Bool) (e2 : Fin s → Bool) :
    subsetSum (Fin.append v w) (Fin.append e1 e2) = subsetSum v e1 + subsetSum w e2 := by
  unfold subsetSum
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    simp [Fin.append_left]
  · apply Finset.sum_congr rfl; intro j _
    simp [Fin.append_right]

omit [Fintype G] in
/-- Convolution formula for appending `s` elements to a `k`-tuple. -/
lemma tupleRep_append {k s : ℕ} (v : Fin k → G) (w : Fin s → G) (g : G) :
    tupleRep (Fin.append v w) g =
      ∑ e2 : Fin s → Bool, tupleRep v (g - subsetSum w e2) := by
  classical
  unfold tupleRep
  let eqv : (Fin (k + s) → Bool) ≃ (Fin k → Bool) × (Fin s → Bool) :=
    { toFun := fun e ↦ (fun i ↦ e (Fin.castAdd s i), fun j ↦ e (Fin.natAdd k j))
      invFun := fun p ↦ Fin.append p.1 p.2
      left_inv := fun e ↦ by
        funext x
        refine Fin.addCases ?_ ?_ x
        · intro i; simp [Fin.append_left]
        · intro j; simp [Fin.append_right]
      right_inv := fun ⟨e1, e2⟩ ↦ by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  have hcard : (Finset.univ.filter fun e : Fin (k + s) → Bool ↦
      subsetSum (Fin.append v w) e = g).card =
      ((Finset.univ : Finset ((Fin k → Bool) × (Fin s → Bool))).filter fun p ↦
        subsetSum v p.1 = g - subsetSum w p.2).card := by
    apply Finset.card_bij (fun e _ ↦ eqv e)
    · intro e he
      have hhe := (Finset.mem_filter.mp he).2
      have he_eq : e = Fin.append (eqv e).1 (eqv e).2 := (eqv.left_inv e).symm
      rw [he_eq, subsetSum_append] at hhe
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_sub_of_add_eq hhe⟩
    · intro e1 _ e2 _ h; exact eqv.injective h
    · intro p hp
      refine ⟨eqv.symm p, ?_, eqv.right_inv p⟩
      have hhp := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change subsetSum (Fin.append v w) (Fin.append p.1 p.2) = g
      rw [subsetSum_append, hhp, sub_add_cancel]
  rw [hcard]
  have hsigma : ((Finset.univ : Finset ((Fin k → Bool) × (Fin s → Bool))).filter fun p ↦
      subsetSum v p.1 = g - subsetSum w p.2).card =
      ∑ e2 : Fin s → Bool,
        (Finset.univ.filter fun e1 : Fin k → Bool ↦ subsetSum v e1 = g - subsetSum w e2).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩)
    · intro p hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
    · intro p1 _ p2 _ h
      cases p1; cases p2; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨e2, e1⟩ h
      rw [Finset.mem_sigma, Finset.mem_filter] at h
      exact ⟨(e1, e2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2⟩, rfl⟩
  exact hsigma

omit [Fintype G] in
lemma tupleRep_append_le {k s : ℕ} (v : Fin k → G) (w : Fin s → G) {M : ℕ}
    (hM : ∀ g : G, tupleRep v g ≤ M) (g : G) :
    tupleRep (Fin.append v w) g ≤ 2 ^ s * M := by
  rw [tupleRep_append]
  calc ∑ e2 : Fin s → Bool, tupleRep v (g - subsetSum w e2)
      ≤ ∑ _e2 : Fin s → Bool, M := Finset.sum_le_sum fun _ _ ↦ hM _
    _ = 2 ^ s * M := by simp

/-! ### Bridge from with-replacement tuples to without-replacement `k`-subsets -/

section Bridge
open scoped Classical

omit [Fintype G] in
lemma tupleRep_eq_repCount_of_injective {k : ℕ} {v : Fin k → G} (hv : Function.Injective v) (g : G) :
    tupleRep v g = repCount (Finset.univ.image v) g := by
  unfold tupleRep repCount
  apply Finset.card_bij (fun e _ ↦ (Finset.univ.filter fun i : Fin k ↦ e i = true).image v)
  · intro e he
    have hsum : ∑ x ∈ (Finset.univ.filter fun i : Fin k ↦ e i = true).image v, x = subsetSum v e := by
      rw [Finset.sum_image (fun i _ j _ h ↦ hv h)]
      unfold subsetSum
      rw [Finset.sum_filter]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hsum.trans (Finset.mem_filter.mp he).2⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  · intro e1 _ e2 _ heq
    funext i
    have hiff : e1 i = true ↔ e2 i = true := by
      have h1 : v i ∈ (Finset.univ.filter fun j : Fin k ↦ e1 j = true).image v ↔ e1 i = true := by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hji⟩ ↦ hv hji ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
      have h2 : v i ∈ (Finset.univ.filter fun j : Fin k ↦ e2 j = true).image v ↔ e2 i = true := by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hji⟩ ↦ hv hji ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
      rw [← h1, heq, h2]
    cases h1 : e1 i <;> cases h2 : e2 i <;> simp_all
  · intro S hS
    have hSsub : S ⊆ Finset.univ.image v := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    let e : Fin k → Bool := fun i ↦ decide (v i ∈ S)
    have himg : (Finset.univ.filter fun i : Fin k ↦ e i = true).image v = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e,
        decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hSsub hx)
        exact ⟨i, hx, rfl⟩
    refine ⟨e, ?_, himg⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsum : subsetSum v e = ∑ x ∈ S, x := by
      rw [← himg, Finset.sum_image (fun i _ j _ h ↦ hv h)]
      unfold subsetSum
      rw [Finset.sum_filter]
    exact hsum.trans (Finset.mem_filter.mp hS).2

lemma isBalancedTuple_iff_isBalanced_of_injective {k : ℕ} {v : Fin k → G}
    (hv : Function.Injective v) (ε : ℝ) :
    IsBalancedTuple ε v ↔ IsBalanced ε (Finset.univ.image v) := by
  have hcard : (Finset.univ.image v).card = k := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  unfold IsBalancedTuple IsBalanced
  simp_rw [hcard, tupleRep_eq_repCount_of_injective hv]

omit [AddCommGroup G] in
/-- Exact `k!`-to-1 fiber count of injective `Fin k → G` tuples mapping to a `k`-subset `A`. -/
lemma card_injective_tuples_with_image {k : ℕ} (A : Finset G) (hA : A.card = k) :
    (Finset.univ.filter fun v : Fin k → G ↦ Function.Injective v ∧ Finset.univ.image v = A).card =
      Nat.factorial k := by
  have hbij : (Finset.univ.filter fun v : Fin k → G ↦
      Function.Injective v ∧ Finset.univ.image v = A).card = Fintype.card (Fin k ≃ {x : G // x ∈ A}) := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun v hv ↦
      Equiv.ofBijective (fun i : Fin k ↦ (⟨v i, by
        have h := (Finset.mem_filter.mp hv).2.2
        rw [← h]; exact Finset.mem_image_of_mem v (Finset.mem_univ i)⟩ : {x : G // x ∈ A})) ⟨
        fun i j hij ↦ (Finset.mem_filter.mp hv).2.1 (Subtype.mk.inj hij),
        fun y ↦ by
          have h := (Finset.mem_filter.mp hv).2.2
          have hy : y.1 ∈ Finset.univ.image v := h.symm ▸ y.2
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
          exact ⟨i, Subtype.ext hi⟩⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro v1 _ v2 _ heq
      funext i
      have := congrArg (fun e : Fin k ≃ {x : G // x ∈ A} ↦ (e i : G)) heq
      exact this
    · intro e _
      let v : Fin k → G := fun i ↦ (e i : G)
      have hv_inj : Function.Injective v := fun i j h ↦ e.injective (Subtype.ext h)
      have hv_img : Finset.univ.image v = A := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, v]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_inj, hv_img⟩, ?_⟩
      ext i; rfl
  rw [hbij]
  have heqv : Fintype.card (Fin k ≃ {x : G // x ∈ A}) = Fintype.card (Equiv.Perm (Fin k)) := by
    let eA : {x : G // x ∈ A} ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hA])
    exact Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) eA)
  rw [heqv, Fintype.card_perm, Fintype.card_fin]

lemma card_bad_subsets_mul_factorial_le {k : ℕ} (ε : ℝ) :
    (((Finset.univ : Finset G).powersetCard k).filter (fun A ↦ ¬ IsBalanced ε A)).card *
      Nat.factorial k ≤
    (Finset.univ.filter fun v : Fin k → G ↦ ¬ IsBalancedTuple ε v).card := by
  let badSets := ((Finset.univ : Finset G).powersetCard k).filter (fun A ↦ ¬ IsBalanced ε A)
  let fiber : Finset G → Finset (Fin k → G) :=
    fun A ↦ Finset.univ.filter fun v : Fin k → G ↦ Function.Injective v ∧ Finset.univ.image v = A
  have hdisj : (badSets : Set (Finset G)).PairwiseDisjoint fiber := by
    intro A1 _ A2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((Finset.mem_filter.mp hv1).2.2.symm.trans (Finset.mem_filter.mp hv2).2.2)
  have hsub : badSets.biUnion fiber ⊆
      Finset.univ.filter (fun v : Fin k → G ↦ ¬ IsBalancedTuple ε v) := by
    intro v hv
    obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨_, hv_inj, hv_img⟩ := Finset.mem_filter.mp hvA
    have hnotA := (Finset.mem_filter.mp hA).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [isBalancedTuple_iff_isBalanced_of_injective hv_inj, hv_img]
    exact hnotA
  calc badSets.card * Nat.factorial k
      = ∑ _A ∈ badSets, Nat.factorial k := by simp
    _ = ∑ A ∈ badSets, (fiber A).card := by
          apply Finset.sum_congr rfl
          intro A hA
          exact (card_injective_tuples_with_image A
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2).symm
    _ = (badSets.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ.filter fun v : Fin k → G ↦ ¬ IsBalancedTuple ε v).card :=
          Finset.card_le_card hsub

/-- Bridge from with-replacement failure rate to without-replacement `successProbability`. -/
lemma one_sub_successProbability_le {k : ℕ} (hk : k ≤ Fintype.card G) (ε : ℝ) :
    1 - successProbability G ε k ≤
      ((Finset.univ.filter fun v : Fin k → G ↦ ¬ IsBalancedTuple ε v).card : ℝ) /
        (Nat.descFactorial (Fintype.card G) k : ℝ) := by
  set n := Fintype.card G
  have hpow_card : ((Finset.univ : Finset G).powersetCard k).card = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hchoose_pos : 0 < n.choose k := Nat.choose_pos hk
  have hchoose_Rpos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast hchoose_pos
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdesc_eq : (Nat.descFactorial n k : ℝ) = (n.choose k : ℝ) * (Nat.factorial k : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n k
    have hR : (Nat.descFactorial n k : ℝ) = (Nat.factorial k : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast h
    linarith
  have hsplit : (((Finset.univ : Finset G).powersetCard k).filter (IsBalanced ε)).card +
      (((Finset.univ : Finset G).powersetCard k).filter (fun A ↦ ¬ IsBalanced ε A)).card =
      n.choose k := by
    rw [← hpow_card]
    exact Finset.card_filter_add_card_filter_not _
  have h1sub : 1 - successProbability G ε k =
      ((((Finset.univ : Finset G).powersetCard k).filter (fun A ↦ ¬ IsBalanced ε A)).card : ℝ) /
        (n.choose k : ℝ) := by
    unfold successProbability
    rw [hpow_card]
    have hsplitR : ((((Finset.univ : Finset G).powersetCard k).filter (IsBalanced ε)).card : ℝ) +
        ((((Finset.univ : Finset G).powersetCard k).filter (fun A ↦ ¬ IsBalanced ε A)).card : ℝ) =
        (n.choose k : ℝ) := by exact_mod_cast hsplit
    field_simp [hchoose_Rpos.ne']
    linarith
  rw [h1sub, hdesc_eq]
  have hbad : ((((Finset.univ : Finset G).powersetCard k).filter (fun A ↦ ¬ IsBalanced ε A)).card : ℝ) *
      (Nat.factorial k : ℝ) ≤
      ((Finset.univ.filter fun v : Fin k → G ↦ ¬ IsBalancedTuple ε v).card : ℝ) := by
    exact_mod_cast card_bad_subsets_mul_factorial_le (G := G) (k := k) ε
  rw [div_le_div_iff₀ hchoose_Rpos (mul_pos hchoose_Rpos hfac_pos)]
  nlinarith

end Bridge

/-- Elementary falling-factorial lower bound: `(n)_k / n^k ≥ 1 - k^2 / n`. -/
lemma descFactorial_div_pow_ge (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    1 - (k : ℝ) ^ 2 / (n : ℝ) ≤ (Nat.descFactorial n k : ℝ) / (n : ℝ) ^ k := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ n := by omega
    have hprev := ih hk_le
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ (n : ℝ) k]
    have hfac : ((n - k : ℕ) : ℝ) / (n : ℝ) = 1 - (k : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hk_le]
      field_simp [hn_pos.ne']
    have heq : ((n - k : ℕ) : ℝ) * (Nat.descFactorial n k : ℝ) / ((n : ℝ) ^ k * (n : ℝ)) =
        ((n - k : ℕ) : ℝ) / (n : ℝ) * ((Nat.descFactorial n k : ℝ) / (n : ℝ) ^ k) := by ring
    rw [heq, hfac]
    have h1_nn : (0 : ℝ) ≤ 1 - (k : ℝ) / (n : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
      rw [sub_nonneg, div_le_one hn_pos]; exact this
    have hprod : (1 - (k : ℝ) / (n : ℝ)) * (1 - (k : ℝ) ^ 2 / (n : ℝ)) ≤
        (1 - (k : ℝ) / (n : ℝ)) * ((Nat.descFactorial n k : ℝ) / (n : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hprev h1_nn
    have hstep : 1 - ((k + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ≤
        (1 - (k : ℝ) / (n : ℝ)) * (1 - (k : ℝ) ^ 2 / (n : ℝ)) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 / (n : ℝ) ^ 2 := by positivity
      have hkn : (k : ℝ) / (n : ℝ) ≤ (2 * (k : ℝ) + 1) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hn_pos.le; linarith
      push_cast
      have hdiff : (1 - (k : ℝ) / (n : ℝ)) * (1 - (k : ℝ) ^ 2 / (n : ℝ)) -
          (1 - ((k : ℝ) + 1) ^ 2 / (n : ℝ)) =
          ((k : ℝ) + 1) / (n : ℝ) + (k : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']; ring
      linarith [show (0 : ℝ) ≤ ((k : ℝ) + 1) / (n : ℝ) by positivity]
    exact le_trans hstep hprod

end JSP000984
