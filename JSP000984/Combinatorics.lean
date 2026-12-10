import JSP000984.Defs

open Finset BigOperators
open scoped Classical

namespace JSP000984

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-! ### Lemma 1 (G. L. Watson, in Erdős-Hall 1976, pp. 174-175) -/

/-- Watson's Lemma (Lemma 1 of Erdős-Hall 1976) in sharp exact integer form:
given `E : Finset (Fin m → Bool)`, there exists `p ≤ m` such that
`E.card ≤ 2 ^ (m - p)` and the number of tuples `v : Fin m → G` solving
`∑ i, e_i v_i = 0` for all `e ∈ E` is at most `|G| ^ p`. -/
theorem watson_lemma {m : ℕ} (E : Finset (Fin m → Bool)) :
    ∃ p : ℕ, p ≤ m ∧ E.card ≤ 2 ^ (m - p) ∧
      (Finset.univ.filter fun v : Fin m → G ↦ ∀ e ∈ E, subsetSum v e = 0).card ≤
        (Fintype.card G) ^ p := by
  classical
  -- Property `P K`: distinct vectors in `E` remain distinct when restricted outside `K`.
  let P : Finset (Fin m) → Prop :=
    fun K ↦ ∀ e1 ∈ E, ∀ e2 ∈ E, (∀ i ∉ K, e1 i = e2 i) → e1 = e2
  let goodSets : Finset (Finset (Fin m)) := Finset.univ.filter P
  have hemp : (∅ : Finset (Fin m)) ∈ goodSets := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e1 _ e2 _ h ↦ ?_⟩
    funext i; exact h i (Finset.notMem_empty i)
  obtain ⟨K, hK_mem, hK_max⟩ := Finset.exists_max_image goodSets Finset.card ⟨∅, hemp⟩
  have hK_P : P K := (Finset.mem_filter.mp hK_mem).2
  have hK_le : K.card ≤ m := by
    calc K.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ K
      _ = m := by simp
  refine ⟨K.card, hK_le, ?_, ?_⟩
  · -- Part 1: `E` injects into `({i : Fin m // i ∉ K} → Bool)`, which has size `2 ^ (m - K.card)`.
    have hcard_dom : Fintype.card {i : Fin m // i ∉ K} = m - K.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp [Fintype.card_coe]
    have hinj : Function.Injective (fun e : E ↦ (fun i : {i : Fin m // i ∉ K} ↦ e.1 i)) := by
      rintro ⟨e1, h1⟩ ⟨e2, h2⟩ heq
      apply Subtype.ext
      exact hK_P e1 h1 e2 h2 fun i hi ↦ congrFun heq ⟨i, hi⟩
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, hcard_dom] at hle
    exact hle
  · -- Part 2: solutions inject into `(K → G)`, which has size `|G| ^ K.card`.
    let sols := Finset.univ.filter fun v : Fin m → G ↦ ∀ e ∈ E, subsetSum v e = 0
    have hdet : ∀ i0 ∉ K, ∃ e1 ∈ E, ∃ e2 ∈ E,
        (∀ i ∉ insert i0 K, e1 i = e2 i) ∧ e1 i0 = true ∧ e2 i0 = false := by
      intro i0 hi0
      have hnotP : ¬ P (insert i0 K) := by
        intro hP_ins
        have hmem : insert i0 K ∈ goodSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_ins⟩
        have hle := hK_max (insert i0 K) hmem
        rw [Finset.card_insert_of_notMem hi0] at hle
        omega
      dsimp only [P] at hnotP
      push Not at hnotP
      obtain ⟨e1, h1, e2, h2, hagree, hne⟩ := hnotP
      have hdiff_i0 : e1 i0 ≠ e2 i0 := by
        intro heq_i0
        apply hne
        exact hK_P e1 h1 e2 h2 fun i hi ↦ by
          by_cases hii : i = i0
          · subst hii; exact heq_i0
          · exact hagree i fun hmem ↦ by
              rcases Finset.mem_insert.mp hmem with rfl | hK
              · exact hii rfl
              · exact hi hK
      cases h10 : e1 i0 <;> cases h20 : e2 i0
      · exact absurd (h10.trans h20.symm) hdiff_i0
      · exact ⟨e2, h2, e1, h1, fun i hi ↦ (hagree i hi).symm, h20, h10⟩
      · exact ⟨e1, h1, e2, h2, hagree, h10, h20⟩
      · exact absurd (h10.trans h20.symm) hdiff_i0
    have hinj : Function.Injective (fun v : sols ↦ (fun i : K ↦ v.1 i.1)) := by
      rintro ⟨v1, hv1⟩ ⟨v2, hv2⟩ heq
      apply Subtype.ext
      funext i0
      by_cases hi0 : i0 ∈ K
      · exact congrFun heq ⟨i0, hi0⟩
      · obtain ⟨e1, h1, e2, h2, hagree, h10, h20⟩ := hdet i0 hi0
        have hv1_sol := (Finset.mem_filter.mp hv1).2
        have hv2_sol := (Finset.mem_filter.mp hv2).2
        have hsub : ∀ v : Fin m → G, (∀ e ∈ E, subsetSum v e = 0) →
            v i0 + ∑ i ∈ K, (if e1 i then v i else 0) = ∑ i ∈ K, (if e2 i then v i else 0) := by
          intro v hv
          have he1 := hv e1 h1
          have he2 := hv e2 h2
          have hdiff : subsetSum v e1 = subsetSum v e2 := he1.trans he2.symm
          unfold subsetSum at hdiff
          rw [← Finset.sum_add_sum_compl (insert i0 K),
              ← Finset.sum_add_sum_compl (insert i0 K)] at hdiff
          have hcompl : ∑ i ∈ (insert i0 K)ᶜ, (if e1 i then v i else 0) =
              ∑ i ∈ (insert i0 K)ᶜ, (if e2 i then v i else 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hagree i (Finset.mem_compl.mp hi)]
          have hcancel := add_right_cancel (hdiff.trans (by rw [hcompl]))
          rw [Finset.sum_insert hi0, Finset.sum_insert hi0, h10, h20] at hcancel
          simpa using hcancel
        have h1eq := hsub v1 hv1_sol
        have h2eq := hsub v2 hv2_sol
        have hK1 : ∑ i ∈ K, (if e1 i then v1 i else 0) = ∑ i ∈ K, (if e1 i then v2 i else 0) := by
          apply Finset.sum_congr rfl; intro i hi
          have hvi : v1 i = v2 i := congrFun heq ⟨i, hi⟩
          rw [hvi]
        have hK2 : ∑ i ∈ K, (if e2 i then v1 i else 0) = ∑ i ∈ K, (if e2 i then v2 i else 0) := by
          apply Finset.sum_congr rfl; intro i hi
          have hvi : v1 i = v2 i := congrFun heq ⟨i, hi⟩
          rw [hvi]
        rw [hK1, hK2, ← h2eq] at h1eq
        exact add_right_cancel h1eq
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe] at hle
    exact hle

/-! ### Lemma 5 (Collision second moment, pure elementary double counting, zero characters!) -/

open scoped Classical in
/-- `N_H(g)`: number of `e : Fin s → Bool` such that `g - ∑ i, e_i v_i ∈ H`. -/
noncomputable def hitCount (H : Finset G) {s : ℕ} (v : Fin s → G) (g : G) : ℕ :=
  (Finset.univ.filter fun e : Fin s → Bool ↦ g - subsetSum v e ∈ H).card

lemma sum_hitCount (H : Finset G) {s : ℕ} (v : Fin s → G) :
    ∑ g : G, hitCount H v g = 2 ^ s * H.card := by
  classical
  unfold hitCount
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ e : Fin s → Bool,
      ∑ g : G, (if g - subsetSum v e ∈ H then 1 else 0) = H.card := by
    intro e
    rw [← Finset.card_filter]
    apply Finset.card_bij (fun g _ ↦ g - subsetSum v e)
    · intro g hg; exact (Finset.mem_filter.mp hg).2
    · intro g1 _ g2 _ h; exact sub_left_inj.mp h
    · intro h hh
      exact ⟨h + subsetSum v e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hh]⟩, by simp⟩
  simp_rw [hinner]
  simp

/-- For two distinct `e1 ≠ e2 : Fin s → Bool` and any target `d : G`, the number of tuples
`v : Fin s → G` with `subsetSum v e2 - subsetSum v e1 = d` is exactly `|G| ^ (s - 1)`. -/
lemma card_tuples_sub_subsetSum_eq {s : ℕ} {e1 e2 : Fin s → Bool} (hne : e1 ≠ e2) (d : G) :
    (Finset.univ.filter fun v : Fin s → G ↦ subsetSum v e2 - subsetSum v e1 = d).card *
      Fintype.card G = (Fintype.card G) ^ s := by
  classical
  have hex : ∃ i0 : Fin s, e1 i0 ≠ e2 i0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i0, hi0⟩ := hex
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i0
  let rest := ({i0}ᶜ : Finset (Fin s))
  let diffSum : (Fin s → G) → G := fun v ↦
    ∑ i ∈ rest, ((if e2 i then v i else 0) - (if e1 i then v i else 0))
  have hdecomp : ∀ v : Fin s → G,
      subsetSum v e2 - subsetSum v e1 =
        ((if e2 i0 then v i0 else 0) - (if e1 i0 then v i0 else 0)) + diffSum v := by
    intro v
    unfold subsetSum diffSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl {i0}]
    simp [rest]
  -- For fixed `w : rest → G`, there is a unique `v i0` solving the equation.
  have hbij : (Finset.univ.filter fun v : Fin s → G ↦ subsetSum v e2 - subsetSum v e1 = d).card =
      Fintype.card (rest → G) := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun v _ ↦ (fun i : rest ↦ v i.1))
    · intro _ _; exact Finset.mem_univ _
    · intro v1 hv1 v2 hv2 heq
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      rw [hdecomp v1] at h1
      rw [hdecomp v2] at h2
      have hdiff_eq : diffSum v1 = diffSum v2 := by
        unfold diffSum
        apply Finset.sum_congr rfl; intro i hi
        have := congrFun heq ⟨i, hi⟩
        rw [this]
      rw [hdiff_eq] at h1
      have hterm : (if e2 i0 then v1 i0 else 0) - (if e1 i0 then v1 i0 else 0) =
          (if e2 i0 then v2 i0 else 0) - (if e1 i0 then v2 i0 else 0) :=
        add_right_cancel (h1.trans h2.symm)
      have hv_i0 : v1 i0 = v2 i0 := by
        cases h10 : e1 i0 <;> cases h20 : e2 i0 <;> simp_all
      funext i
      by_cases hi : i = i0
      · subst hi; exact hv_i0
      · exact congrFun heq ⟨i, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hi)⟩
    · intro w _
      let D : G := ∑ i : rest, ((if e2 i.1 then w i else 0) - (if e1 i.1 then w i else 0))
      let x0 : G := if e2 i0 then (d - D) else (D - d)
      let v : Fin s → G := fun i ↦ if hi : i ∈ rest then w ⟨i, hi⟩ else x0
      have hv_rest : ∀ i (hi : i ∈ rest), v i = w ⟨i, hi⟩ := fun i hi ↦ by simp [v, hi]
      have hv_i0 : v i0 = x0 := by simp [v, rest]
      have hv_diff : diffSum v = D := by
        unfold diffSum D
        rw [← Finset.sum_coe_sort rest]
        apply Finset.sum_congr rfl; intro i _
        rw [hv_rest i.1 i.2]
      have hv_sol : subsetSum v e2 - subsetSum v e1 = d := by
        rw [hdecomp v, hv_i0, hv_diff]
        cases h10 : e1 i0 <;> cases h20 : e2 i0
        · exact absurd (h10.trans h20.symm) hi0
        · simp [x0, h20]
        · simp [x0, h20]
        · exact absurd (h10.trans h20.symm) hi0
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_sol⟩, ?_⟩
      funext i; exact hv_rest i.1 i.2
  rw [hbij, Fintype.card_fun, Fintype.card_coe]
  have hrest_card : rest.card = s - 1 := by
    simp [rest, Finset.card_compl]
  rw [hrest_card, ← pow_succ, Nat.sub_add_cancel hs_pos]

/-- Exact Lemma 5 of Erdős-Hall (1976) in pure integer form (no division, no characters):
`|G| * ∑ v, ∑ g, (hitCount H v g * (hitCount H v g - 1)) = |G|^s * |H|^2 * (4^s - 2^s)`. -/
theorem lemma5_exact (H : Finset G) (s : ℕ) :
    Fintype.card G *
      ∑ v : Fin s → G, ∑ g : G, (hitCount H v g * (hitCount H v g - 1)) =
      (Fintype.card G) ^ s * H.card ^ 2 * (4 ^ s - 2 ^ s) := by
  classical
  -- Step 1: For fixed `v, g`, `N*(N-1)` counts ordered pairs `(e1, e2)` with `e1 ≠ e2` and both hitting `H`.
  have hpair : ∀ (v : Fin s → G) (g : G),
      hitCount H v g * (hitCount H v g - 1) =
        ∑ e1 : Fin s → Bool, ∑ e2 : Fin s → Bool,
          if e1 ≠ e2 ∧ g - subsetSum v e1 ∈ H ∧ g - subsetSum v e2 ∈ H then 1 else 0 := by
    intro v g
    let S := Finset.univ.filter fun e : Fin s → Bool ↦ g - subsetSum v e ∈ H
    have h1 : (S.offDiag).card = S.card * S.card - S.card := Finset.offDiag_card S
    have h2 : S.card * (S.card - 1) = S.card * S.card - S.card := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [show hitCount H v g = S.card from rfl, h2, ← h1]
    rw [Finset.card_eq_sum_ones]
    have hprod : (∑ x ∈ S.offDiag, (1 : ℕ)) =
        ∑ p ∈ (Finset.univ : Finset ((Fin s → Bool) × (Fin s → Bool))),
          if p.1 ≠ p.2 ∧ g - subsetSum v p.1 ∈ H ∧ g - subsetSum v p.2 ∈ H then 1 else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext ⟨e1, e2⟩
      simp only [S, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hprod, Fintype.sum_prod_type]
  simp_rw [hpair]
  -- Swap sums: outer `(e1, e2)`, inner `(v, g)`.
  have hswap1 :
      (∑ v : Fin s → G, ∑ g : G, ∑ e1 : Fin s → Bool, ∑ e2 : Fin s → Bool,
        if e1 ≠ e2 ∧ g - subsetSum v e1 ∈ H ∧ g - subsetSum v e2 ∈ H then 1 else 0) =
      ∑ e1 : Fin s → Bool, ∑ e2 : Fin s → Bool,
        ∑ v : Fin s → G, ∑ g : G,
          if e1 ≠ e2 ∧ g - subsetSum v e1 ∈ H ∧ g - subsetSum v e2 ∈ H then 1 else 0 := by
    calc _ = ∑ v : Fin s → G, ∑ e1 : Fin s → Bool, ∑ g : G, ∑ e2 : Fin s → Bool, _ := by
              apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
      _ = ∑ e1 : Fin s → Bool, ∑ v : Fin s → G, ∑ g : G, ∑ e2 : Fin s → Bool, _ := Finset.sum_comm
      _ = ∑ e1 : Fin s → Bool, ∑ v : Fin s → G, ∑ e2 : Fin s → Bool, ∑ g : G, _ := by
              apply Finset.sum_congr rfl; intro e1 _
              apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
      _ = _ := by
              apply Finset.sum_congr rfl; intro e1 _; exact Finset.sum_comm
  rw [hswap1, Finset.mul_sum]
  -- For each `e1 ≠ e2`, substitute `h1 = g - subsetSum v e1 ∈ H`, `h2 = g - subsetSum v e2 ∈ H`.
  have hinner : ∀ (e1 e2 : Fin s → Bool),
      Fintype.card G * (∑ v : Fin s → G, ∑ g : G,
        if e1 ≠ e2 ∧ g - subsetSum v e1 ∈ H ∧ g - subsetSum v e2 ∈ H then 1 else 0) =
      if e1 ≠ e2 then (Fintype.card G) ^ s * H.card ^ 2 else 0 := by
    intro e1 e2
    by_cases hne : e1 = e2
    · subst hne; simp
    · simp only [hne, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      have hcount : (∑ v : Fin s → G, ∑ g : G,
          if g - subsetSum v e1 ∈ H ∧ g - subsetSum v e2 ∈ H then 1 else 0) =
          ∑ h1 ∈ H, ∑ h2 ∈ H,
            (Finset.univ.filter fun v : Fin s → G ↦ subsetSum v e2 - subsetSum v e1 = h1 - h2).card := by
        have hLHS : (∑ v : Fin s → G, ∑ g : G,
            if g - subsetSum v e1 ∈ H ∧ g - subsetSum v e2 ∈ H then 1 else 0) =
            ((Finset.univ : Finset ((Fin s → G) × G)).filter
              fun p ↦ p.2 - subsetSum p.1 e1 ∈ H ∧ p.2 - subsetSum p.1 e2 ∈ H).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
        have hRHS : (∑ h1 ∈ H, ∑ h2 ∈ H,
            (Finset.univ.filter fun v : Fin s → G ↦ subsetSum v e2 - subsetSum v e1 = h1 - h2).card) =
            (((H ×ˢ H) ×ˢ (Finset.univ : Finset (Fin s → G))).filter
              fun q ↦ subsetSum q.2 e2 - subsetSum q.2 e1 = q.1.1 - q.1.2).card := by
          rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
          apply Finset.sum_congr rfl; intro h1 _
          apply Finset.sum_congr rfl; intro h2 _
          rw [Finset.card_filter]
        rw [hLHS, hRHS]
        apply Finset.card_bij (fun p _ ↦ ((p.2 - subsetSum p.1 e1, p.2 - subsetSum p.1 e2), p.1))
        · intro ⟨v, g⟩ hp
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, Finset.mem_univ _⟩, ?_⟩
          dsimp only; abel
        · rintro ⟨v1, g1⟩ _ ⟨v2, g2⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨⟨hg, _⟩, rfl⟩
          exact Prod.ext rfl (sub_left_inj.mp hg)
        · rintro ⟨⟨h1, h2⟩, v⟩ hq
          obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hq
          obtain ⟨h1H, h2H⟩ := Finset.mem_product.mp (Finset.mem_product.mp hmem).1
          refine ⟨(v, h1 + subsetSum v e1), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · simpa using h1H
            · have h2eq : h1 + subsetSum v e1 - subsetSum v e2 = h2 := by
                calc h1 + subsetSum v e1 - subsetSum v e2
                    = h1 - (subsetSum v e2 - subsetSum v e1) := by abel
                  _ = h1 - (h1 - h2) := by rw [heq]
                  _ = h2 := by abel
              rw [h2eq]; exact h2H
          · simp only [Prod.mk.injEq, and_true]
            refine ⟨by abel, ?_⟩
            calc h1 + subsetSum v e1 - subsetSum v e2
                = h1 - (subsetSum v e2 - subsetSum v e1) := by abel
              _ = h1 - (h1 - h2) := by rw [heq]
              _ = h2 := by abel
      rw [hcount, Finset.mul_sum]
      calc ∑ h1 ∈ H, Fintype.card G * ∑ h2 ∈ H,
              (Finset.univ.filter fun v : Fin s → G ↦ subsetSum v e2 - subsetSum v e1 = h1 - h2).card
          = ∑ h1 ∈ H, ∑ h2 ∈ H,
              (Finset.univ.filter fun v : Fin s → G ↦ subsetSum v e2 - subsetSum v e1 = h1 - h2).card *
                Fintype.card G := by
              apply Finset.sum_congr rfl; intro h1 _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro h2 _; ring
        _ = ∑ h1 ∈ H, ∑ h2 ∈ H, (Fintype.card G) ^ s := by
              apply Finset.sum_congr rfl; intro h1 _
              apply Finset.sum_congr rfl; intro h2 _
              exact card_tuples_sub_subsetSum_eq hne (h1 - h2)
        _ = (Fintype.card G) ^ s * H.card ^ 2 := by
              simp [sq]; ring
  calc ∑ e1 : Fin s → Bool, Fintype.card G * ∑ e2 : Fin s → Bool, ∑ v : Fin s → G, ∑ g : G,
          (if e1 ≠ e2 ∧ g - subsetSum v e1 ∈ H ∧ g - subsetSum v e2 ∈ H then 1 else 0)
      = ∑ e1 : Fin s → Bool, ∑ e2 : Fin s → Bool,
          if e1 ≠ e2 then (Fintype.card G) ^ s * H.card ^ 2 else 0 := by
          apply Finset.sum_congr rfl; intro e1 _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e2 _
          exact hinner e1 e2
    _ = ((Finset.univ : Finset (Fin s → Bool)).offDiag).card * ((Fintype.card G) ^ s * H.card ^ 2) := by
          rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
          congr 2
          ext ⟨e1, e2⟩
          simp [Finset.mem_offDiag]
    _ = (Fintype.card G) ^ s * H.card ^ 2 * (4 ^ s - 2 ^ s) := by
          rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
          have h4 : 2 ^ s * 2 ^ s = 4 ^ s := by rw [← mul_pow]; norm_num
          rw [h4]; ring

/-! ### Lemma 4 (Erdős-Rényi 1965 equation (1.3) / Erdős-Hall 1976 Lemma 4) -/

/-- Exact variance identity for `tupleRep` (derived in 10 lines from Lemma 5 with `H = {0}`!). -/
theorem lemma4_variance (k : ℕ) [Nonempty G] :
    (∑ v : Fin k → G, ∑ g : G,
        ((tupleRep v g : ℝ) - (2 : ℝ) ^ k / (Fintype.card G : ℝ)) ^ 2) =
      (Fintype.card G : ℝ) ^ k * (2 : ℝ) ^ k * (1 - 1 / (Fintype.card G : ℝ)) := by
  classical
  set n := Fintype.card G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hhit_eq : ∀ (v : Fin k → G) (g : G), hitCount ({0} : Finset G) v g = tupleRep v g := by
    intro v g
    unfold hitCount tupleRep
    congr 1; ext e
    simp [sub_eq_zero, eq_comm]
  have h5 := lemma5_exact (G := G) ({0} : Finset G) k
  simp_rw [hhit_eq] at h5
  simp only [Finset.card_singleton, one_pow, mul_one] at h5
  -- Convert `n * ∑ v, ∑ g, (R*(R-1))` to `ℝ` and add `∑ v, ∑ g, R = n^k * 2^k`.
  have hsum_R : ∑ v : Fin k → G, ∑ g : G, (tupleRep v g : ℝ) = (n : ℝ) ^ k * (2 : ℝ) ^ k := by
    have : ∀ v : Fin k → G, ∑ g : G, (tupleRep v g : ℝ) = (2 : ℝ) ^ k := fun v ↦ by
      exact_mod_cast sum_tupleRep v
    simp [this, n]
  have hsum_R2_nat : n * ∑ v : Fin k → G, ∑ g : G, (tupleRep v g * (tupleRep v g - 1)) =
      n ^ k * (4 ^ k - 2 ^ k) := h5
  have hsum_R2 : (n : ℝ) * (∑ v : Fin k → G, ∑ g : G, ((tupleRep v g : ℝ) ^ 2 - (tupleRep v g : ℝ))) =
      (n : ℝ) ^ k * ((4 : ℝ) ^ k - (2 : ℝ) ^ k) := by
    have h4ge2 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
    have hcast : ((n * ∑ v : Fin k → G, ∑ g : G, (tupleRep v g * (tupleRep v g - 1)) : ℕ) : ℝ) =
        ((n ^ k * (4 ^ k - 2 ^ k) : ℕ) : ℝ) := by exact_mod_cast hsum_R2_nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h4ge2, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat] at hcast
    rw [← hcast]
    congr 1
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro v _
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro g _
    cases hr : tupleRep v g with
    | zero => simp
    | succ r =>
      push_cast
      ring
  have hR2 : ∑ v : Fin k → G, ∑ g : G, (tupleRep v g : ℝ) ^ 2 =
      (n : ℝ) ^ k * (2 : ℝ) ^ k + (n : ℝ) ^ k * ((4 : ℝ) ^ k - (2 : ℝ) ^ k) / (n : ℝ) := by
    have hsub : ∑ v : Fin k → G, ∑ g : G, ((tupleRep v g : ℝ) ^ 2 - (tupleRep v g : ℝ)) =
        (∑ v : Fin k → G, ∑ g : G, (tupleRep v g : ℝ) ^ 2) - (n : ℝ) ^ k * (2 : ℝ) ^ k := by
      simp_rw [Finset.sum_sub_distrib]
      rw [hsum_R]
    rw [hsub] at hsum_R2
    have hdiv : (∑ v : Fin k → G, ∑ g : G, (tupleRep v g : ℝ) ^ 2) - (n : ℝ) ^ k * (2 : ℝ) ^ k =
        (n : ℝ) ^ k * ((4 : ℝ) ^ k - (2 : ℝ) ^ k) / (n : ℝ) := by
      rw [eq_div_iff hn_pos.ne']
      linarith
    linarith
  have hexpand : (∑ v : Fin k → G, ∑ g : G,
      ((tupleRep v g : ℝ) - (2 : ℝ) ^ k / (n : ℝ)) ^ 2) =
      (∑ v : Fin k → G, ∑ g : G, (tupleRep v g : ℝ) ^ 2) -
        2 * ((2 : ℝ) ^ k / (n : ℝ)) * (∑ v : Fin k → G, ∑ g : G, (tupleRep v g : ℝ)) +
        (n : ℝ) ^ k * (n : ℝ) * ((2 : ℝ) ^ k / (n : ℝ)) ^ 2 := by
    have hsq : ∀ (v : Fin k → G) (g : G),
        ((tupleRep v g : ℝ) - (2 : ℝ) ^ k / (n : ℝ)) ^ 2 =
          (tupleRep v g : ℝ) ^ 2 - 2 * ((2 : ℝ) ^ k / (n : ℝ)) * (tupleRep v g : ℝ) +
            ((2 : ℝ) ^ k / (n : ℝ)) ^ 2 := fun _ _ ↦ by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hconst : ∑ _v : Fin k → G, ∑ _g : G, ((2 : ℝ) ^ k / (n : ℝ)) ^ 2 =
        (n : ℝ) ^ k * (n : ℝ) * ((2 : ℝ) ^ k / (n : ℝ)) ^ 2 := by
      simp [n]; ring
    rw [hconst]
  rw [hexpand, hR2, hsum_R]
  have h4eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4eq]
  field_simp [hn_pos.ne']
  ring

end JSP000984
