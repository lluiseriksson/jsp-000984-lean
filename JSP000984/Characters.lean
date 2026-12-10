import JSP000984.Combinatorics

open Finset BigOperators Complex
open scoped Classical

namespace JSP000984

/-! ### Self-dual character pairing on finite abelian groups via structure theorem -/

/-- Additive character pairing on `ZMod d`: `χ_d(a, b) = exp(2πi · a.val · b.val / d)`. -/
noncomputable def zmodChar (d : ℕ) (a b : ZMod d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (d : ℂ))

lemma zmodChar_comm (d : ℕ) (a b : ZMod d) : zmodChar d a b = zmodChar d b a := by
  unfold zmodChar; rw [Nat.mul_comm]

lemma zmodChar_zero_right (d : ℕ) (a : ZMod d) : zmodChar d a 0 = 1 := by
  unfold zmodChar; simp

lemma zmodChar_zero_left (d : ℕ) (b : ZMod d) : zmodChar d 0 b = 1 := by
  unfold zmodChar; simp

lemma zmodChar_add_right {d : ℕ} (hd : 1 < d) (a b1 b2 : ZMod d) :
    zmodChar d a (b1 + b2) = zmodChar d a b1 * zmodChar d a b2 := by
  have _ : NeZero d := ⟨by omega⟩
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  unfold zmodChar
  rw [← Complex.exp_add]
  have hmod : (a.val * b1.val + a.val * b2.val) ≡ (a.val * (b1 + b2).val) [MOD d] := by
    change (a.val * b1.val + a.val * b2.val) % d = (a.val * (b1 + b2).val) % d
    rw [ZMod.val_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
  have hmodZ : ((a.val * b1.val + a.val * b2.val : ℕ) : ℤ) ≡ ((a.val * (b1 + b2).val : ℕ) : ℤ) [ZMOD (d : ℤ)] :=
    Int.natCast_modEq_iff.mpr hmod
  have hdvd : (d : ℤ) ∣ ((a.val * (b1 + b2).val : ℕ) : ℤ) - ((a.val * b1.val + a.val * b2.val : ℕ) : ℤ) :=
    hmodZ.dvd
  obtain ⟨k, hk⟩ := hdvd
  have hkC : ((a.val * (b1 + b2).val : ℕ) : ℂ) =
      ((a.val * b1.val : ℕ) : ℂ) + ((a.val * b2.val : ℕ) : ℂ) + (k : ℂ) * (d : ℂ) := by
    have hk' : ((a.val * (b1 + b2).val : ℕ) : ℤ) =
        ((a.val * b1.val + a.val * b2.val : ℕ) : ℤ) + (d : ℤ) * k := by linarith
    have hkC' : ((a.val * (b1 + b2).val : ℕ) : ℂ) =
        ((a.val * b1.val + a.val * b2.val : ℕ) : ℂ) + (d : ℂ) * (k : ℂ) := by exact_mod_cast hk'
    push_cast at hkC' ⊢
    ring_nf at hkC' ⊢
    exact hkC'
  have hexp : 2 * Real.pi * Complex.I * ((a.val * (b1 + b2).val : ℕ) : ℂ) / (d : ℂ) =
      (2 * Real.pi * Complex.I * ((a.val * b1.val : ℕ) : ℂ) / (d : ℂ) +
       2 * Real.pi * Complex.I * ((a.val * b2.val : ℕ) : ℂ) / (d : ℂ)) +
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hkC]
    field_simp [hd_ne]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma zmodChar_sum_right {d : ℕ} [NeZero d] (hd : 1 < d) (a : ZMod d) :
    ∑ b : ZMod d, zmodChar d a b = if a = 0 then (d : ℂ) else 0 := by
  have _ : Fact (1 < d) := ⟨hd⟩
  by_cases ha : a = 0
  · subst ha
    simp only [zmodChar_zero_left, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, ↓reduceIte]
  · simp only [ha, ↓reduceIte]
    have hshift : zmodChar d a 1 * ∑ b : ZMod d, zmodChar d a b = ∑ b : ZMod d, zmodChar d a b := by
      rw [Finset.mul_sum]
      have hterm : ∀ b : ZMod d, zmodChar d a 1 * zmodChar d a b = zmodChar d a (1 + b) :=
        fun b ↦ (zmodChar_add_right hd a 1 b).symm
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod d)) (fun b ↦ zmodChar d a b)
    have hne1 : zmodChar d a 1 ≠ 1 := by
      unfold zmodChar
      rw [ZMod.val_one, mul_one]
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have heqC : ((a.val : ℕ) : ℂ) = (k : ℂ) * (d : ℂ) := by
        have h' : (2 * Real.pi * Complex.I) * ((a.val : ℂ) / (d : ℂ)) =
            (2 * Real.pi * Complex.I) * (k : ℂ) := by
          calc _ = 2 * Real.pi * Complex.I * (a.val : ℂ) / (d : ℂ) := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = _ := by ring
        have hdiv : (a.val : ℂ) / (d : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi h'
        exact (div_eq_iff hd_ne).mp hdiv
      have heqZ : (a.val : ℤ) = k * (d : ℤ) := by exact_mod_cast heqC
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0)
      have ha_lt : a.val < d := ZMod.val_lt a
      have hk_pos : 0 < k := by nlinarith
      have hk_lt : k < 1 := by nlinarith
      omega
    have hmul : (zmodChar d a 1 - 1) * ∑ b : ZMod d, zmodChar d a b = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)

/-- Existence of a symmetric bi-multiplicative orthogonal pairing `χ : G → G → ℂ` on any
finite abelian group `G`. -/
lemma exists_selfDual_pairing (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ χ : G → G → ℂ,
      (∀ x y, χ x y = χ y x) ∧
      (∀ x, χ x 0 = 1) ∧
      (∀ x y1 y2, χ x (y1 + y2) = χ x y1 * χ x y2) ∧
      (∀ x, ∑ y : G, χ x y = if x = 0 then (Fintype.card G : ℂ) else 0) := by
  classical
  obtain ⟨ι, hι, d, hd, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let _ : Fintype ι := hι
  have _ : ∀ i : ι, NeZero (d i) := fun i ↦ ⟨by have := hd i; omega⟩
  let eDS : DirectSum ι (fun i ↦ ZMod (d i)) ≃+ (Π i : ι, ZMod (d i)) :=
    { toFun := fun x i ↦ x i
      invFun := fun f ↦ ∑ i : ι, DirectSum.of (fun j ↦ ZMod (d j)) i (f i)
      left_inv := fun x ↦ by
        ext j
        simp [DirectSum.of_apply]
      right_inv := fun f ↦ by
        funext j
        simp [DirectSum.of_apply]
      map_add' := fun x y ↦ by funext i; simp }
  let eProd : G ≃+ (Π i : ι, ZMod (d i)) := e.trans eDS
  let χ : G → G → ℂ := fun x y ↦ ∏ i : ι, zmodChar (d i) (eProd x i) (eProd y i)
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · intro x y; unfold χ; apply Finset.prod_congr rfl; intro i _; exact zmodChar_comm _ _ _
  · intro x; unfold χ; simp [zmodChar_zero_right]
  · intro x y1 y2
    unfold χ
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    rw [map_add, Pi.add_apply, zmodChar_add_right (hd i)]
  · intro x
    have hsum : ∑ y : G, χ x y = ∑ f : (Π i : ι, ZMod (d i)), ∏ i : ι, zmodChar (d i) (eProd x i) (f i) :=
      Equiv.sum_comp eProd.toEquiv (fun f ↦ ∏ i : ι, zmodChar (d i) (eProd x i) (f i))
    rw [hsum, ← Fintype.prod_sum (fun i b ↦ zmodChar (d i) (eProd x i) b)]
    have hterm_sum : ∀ i : ι, ∑ b : ZMod (d i), zmodChar (d i) (eProd x i) b =
        if eProd x i = 0 then (d i : ℂ) else 0 := fun i ↦ zmodChar_sum_right (hd i) (eProd x i)
    simp_rw [hterm_sum]
    by_cases hx : x = 0
    · subst hx
      simp only [map_zero, Pi.zero_apply, ↓reduceIte]
      have hcard : Fintype.card G = ∏ i : ι, d i := by
        rw [Fintype.card_congr eProd.toEquiv, Fintype.card_pi]
        apply Finset.prod_congr rfl; intro i _; exact ZMod.card (d i)
      rw [hcard, Nat.cast_prod]
    · simp only [hx, ↓reduceIte]
      have hex : ∃ i0 : ι, eProd x i0 ≠ 0 := by
        by_contra hall; push Not at hall
        apply hx
        exact eProd.injective (by rw [map_zero]; funext i; exact hall i)
      obtain ⟨i0, hi0⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

/-! ### Lemma 2 (Erdős-Hall 1976, pp. 175-176) in exact `ℕ` form -/

lemma prod_one_add_char {G : Type*} [AddCommGroup G] {χ : G → G → ℂ}
    (h0 : ∀ x, χ x 0 = 1) (hadd : ∀ x y1 y2, χ x (y1 + y2) = χ x y1 * χ x y2)
    {k : ℕ} (x : G) (v : Fin k → G) :
    ∏ j : Fin k, (1 + χ x (v j)) = ∑ e : Fin k → Bool, χ x (subsetSum v e) := by
  have hterm : ∀ e : Fin k → Bool, χ x (subsetSum v e) = ∏ j : Fin k, (if e j then χ x (v j) else 1) := by
    intro e
    unfold subsetSum
    have hprod : ∀ s : Finset (Fin k),
        χ x (∑ j ∈ s, if e j then v j else 0) = ∏ j ∈ s, (if e j then χ x (v j) else 1) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [h0]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.prod_cons, hadd, ih]
        cases e a <;> simp [h0]
    exact hprod Finset.univ
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j b ↦ if b = true then χ x (v j) else 1)]
  apply Finset.prod_congr rfl; intro j _
  rw [Fintype.sum_bool]
  simp [add_comm]

/-- Exact Lemma 2 of Erdős-Hall (1976) in pure integer form (no logs, no division):
if `2 ^ ℓ ≤ |G|`, then for every `m : ℕ`,
`∑ v : Fin ℓ → G, ∑ g : G, (tupleRep v g) ^ m ≤ |G| ^ (ℓ + 1) * 2 ^ (2 ^ m)`. -/
theorem lemma2_moment {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {ℓ : ℕ} (hℓ : 2 ^ ℓ ≤ Fintype.card G) (m : ℕ) :
    ∑ v : Fin ℓ → G, ∑ g : G, (tupleRep v g) ^ m ≤
      (Fintype.card G) ^ (ℓ + 1) * 2 ^ (2 ^ m) := by
  classical
  set n := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos
  obtain ⟨χ, hcomm, h0, hadd, horth⟩ := exists_selfDual_pairing G
  have horth_left : ∀ y : G, ∑ x : G, χ x y = if y = 0 then (n : ℂ) else 0 := by
    intro y; simp_rw [hcomm _ y]; exact horth y
  have hadd_left : ∀ x1 x2 y, χ (x1 + x2) y = χ x1 y * χ x2 y := fun x1 x2 y ↦ by
    rw [hcomm, hadd, hcomm y x1, hcomm y x2]
  have h0_left : ∀ y, χ 0 y = 1 := fun y ↦ by rw [hcomm, h0]
  have hsum_left : ∀ (s : Finset (Fin m)) (φ : Fin m → G) (y : G),
      χ (∑ i ∈ s, φ i) y = ∏ i ∈ s, χ (φ i) y := by
    intro s φ y
    induction s using Finset.cons_induction with
    | empty => simp [h0_left]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, hadd_left, ih]
  -- Step 1: Fourier representation `(n : ℂ) * tupleRep v g = ∑ x, χ x (-g) * ∏ j, (1 + χ x (v j))`.
  have hfourier : ∀ (v : Fin ℓ → G) (g : G),
      (n : ℂ) * (tupleRep v g : ℂ) = ∑ x : G, χ x (-g) * ∏ j : Fin ℓ, (1 + χ x (v j)) := by
    intro v g
    simp_rw [prod_one_add_char h0 hadd, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ e : Fin ℓ → Bool,
        ∑ x : G, χ x (-g) * χ x (subsetSum v e) = if subsetSum v e = g then (n : ℂ) else 0 := by
      intro e
      have : ∀ x : G, χ x (-g) * χ x (subsetSum v e) = χ x (subsetSum v e - g) := fun x ↦ by
        rw [← hadd, neg_add_eq_sub]
      simp_rw [this, horth_left, sub_eq_zero]
    simp_rw [hinner]
    unfold tupleRep
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 2: Relation count `N(φ)` satisfies `∑ h : G, ∏ i, (1 + χ (φ i) h) = n * N(φ)`.
  let relSet : (Fin m → G) → Finset (Fin m → Bool) :=
    fun φ ↦ Finset.univ.filter fun e : Fin m → Bool ↦ subsetSum φ e = 0
  have hrel_sum : ∀ φ : Fin m → G,
      ∑ h : G, ∏ i : Fin m, (1 + χ (φ i) h) = (n : ℂ) * ((relSet φ).card : ℂ) := by
    intro φ
    have hprod : ∀ h : G, ∏ i : Fin m, (1 + χ (φ i) h) = ∑ e : Fin m → Bool, χ (subsetSum φ e) h := by
      intro h
      simp_rw [hcomm (φ _) h, hcomm (subsetSum φ _) h]
      exact prod_one_add_char h0 hadd h φ
    simp_rw [hprod]
    rw [Finset.sum_comm]
    simp_rw [horth]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 3: Exact complex identity for `n^m * ∑ v, ∑ g, R(v, g)^m`.
  have hidentC : (n : ℂ) ^ m * (∑ v : Fin ℓ → G, ∑ g : G, ((tupleRep v g : ℂ) ^ m)) =
      (n : ℂ) ^ (ℓ + 1) * ∑ φ : Fin m → G,
        if ∑ i : Fin m, φ i = 0 then ((relSet φ).card : ℂ) ^ ℓ else 0 := by
    have hpow : ∀ (v : Fin ℓ → G) (g : G),
        (n : ℂ) ^ m * (tupleRep v g : ℂ) ^ m =
          ∑ φ : Fin m → G, (χ (∑ i : Fin m, φ i) (-g)) *
            ∏ j : Fin ℓ, ∏ i : Fin m, (1 + χ (φ i) (v j)) := by
      intro v g
      rw [← mul_pow, hfourier v g, Fintype.sum_pow]
      apply Finset.sum_congr rfl; intro φ _
      rw [Finset.prod_mul_distrib, hsum_left, Finset.prod_comm]
    rw [Finset.mul_sum]
    have hstep1 : (∑ v : Fin ℓ → G, (n : ℂ) ^ m * ∑ g : G, (tupleRep v g : ℂ) ^ m) =
        ∑ v : Fin ℓ → G, ∑ g : G, ∑ φ : Fin m → G,
          (χ (∑ i : Fin m, φ i) (-g)) * ∏ j : Fin ℓ, ∏ i : Fin m, (1 + χ (φ i) (v j)) := by
      apply Finset.sum_congr rfl; intro v _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro g _; exact hpow v g
    rw [hstep1]
    -- Swap sums so `φ` is outer, `g` and `v` are inner.
    have hswap : (∑ v : Fin ℓ → G, ∑ g : G, ∑ φ : Fin m → G,
          (χ (∑ i : Fin m, φ i) (-g)) * ∏ j : Fin ℓ, ∏ i : Fin m, (1 + χ (φ i) (v j))) =
        ∑ φ : Fin m → G,
          (∑ g : G, χ (∑ i : Fin m, φ i) (-g)) *
          (∑ v : Fin ℓ → G, ∏ j : Fin ℓ, ∏ i : Fin m, (1 + χ (φ i) (v j))) := by
      calc _ = ∑ v : Fin ℓ → G, ∑ φ : Fin m → G, ∑ g : G,
                (χ (∑ i : Fin m, φ i) (-g)) * ∏ j : Fin ℓ, ∏ i : Fin m, (1 + χ (φ i) (v j)) := by
                apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
        _ = ∑ φ : Fin m → G, ∑ v : Fin ℓ → G, ∑ g : G,
                (χ (∑ i : Fin m, φ i) (-g)) * ∏ j : Fin ℓ, ∏ i : Fin m, (1 + χ (φ i) (v j)) :=
                Finset.sum_comm
        _ = _ := by
                apply Finset.sum_congr rfl; intro φ _
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap]
    have hsum_g : ∀ x : G, ∑ g : G, χ x (-g) = if x = 0 then (n : ℂ) else 0 := fun x ↦
      (Equiv.sum_comp (Equiv.neg G) (fun g ↦ χ x g)).trans (horth x)
    have hsum_v : ∀ φ : Fin m → G,
        (∑ v : Fin ℓ → G, ∏ j : Fin ℓ, ∏ i : Fin m, (1 + χ (φ i) (v j))) =
          ((n : ℂ) * ((relSet φ).card : ℂ)) ^ ℓ := by
      intro φ
      rw [← Fintype.prod_sum (fun (_ : Fin ℓ) (h : G) ↦ ∏ i : Fin m, (1 + χ (φ i) h))]
      simp_rw [hrel_sum φ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hsum_g, hsum_v]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro φ _
    by_cases h0φ : ∑ i : Fin m, φ i = 0
    · simp only [h0φ, ↓reduceIte, mul_pow, pow_succ]
      ring
    · simp [h0φ]
  -- Step 4: Cast back to `ℕ` and apply Watson's Lemma 1!
  have hidentN : n ^ m * (∑ v : Fin ℓ → G, ∑ g : G, (tupleRep v g) ^ m) =
      n ^ (ℓ + 1) * ∑ φ : Fin m → G,
        if ∑ i : Fin m, φ i = 0 then (relSet φ).card ^ ℓ else 0 := by
    have hC : ((n ^ m * (∑ v : Fin ℓ → G, ∑ g : G, (tupleRep v g) ^ m) : ℕ) : ℂ) =
        ((n ^ (ℓ + 1) * ∑ φ : Fin m → G,
          if ∑ i : Fin m, φ i = 0 then (relSet φ).card ^ ℓ else 0 : ℕ) : ℂ) := by
      push_cast
      exact hidentC
    exact_mod_cast hC
  -- Bound `∑ φ : Fin m → G, (relSet φ).card ^ ℓ ≤ 2 ^ (2 ^ m) * n ^ m` via Lemma 1!
  have hbound : ∑ φ : Fin m → G, (relSet φ).card ^ ℓ ≤ 2 ^ (2 ^ m) * n ^ m := by
    -- Group `φ` by `E = relSet φ : Finset (Fin m → Bool)`.
    have hpart : ∑ φ : Fin m → G, (relSet φ).card ^ ℓ =
        ∑ E : Finset (Fin m → Bool),
          (Finset.univ.filter fun φ : Fin m → G ↦ relSet φ = E).card * E.card ^ ℓ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := relSet) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro E _
      have : ∑ φ ∈ Finset.univ.filter (fun φ : Fin m → G ↦ relSet φ = E), (relSet φ).card ^ ℓ =
          ∑ _φ ∈ Finset.univ.filter (fun φ : Fin m → G ↦ relSet φ = E), E.card ^ ℓ := by
        apply Finset.sum_congr rfl; intro φ hφ
        rw [(Finset.mem_filter.mp hφ).2]
      rw [this, Finset.sum_const, smul_eq_mul]
    rw [hpart]
    have hterm_le : ∀ E : Finset (Fin m → Bool),
        (Finset.univ.filter fun φ : Fin m → G ↦ relSet φ = E).card * E.card ^ ℓ ≤ n ^ m := by
      intro E
      obtain ⟨p, hpm, hE_le, hsol_le⟩ := watson_lemma (G := G) E
      have hsub : (Finset.univ.filter fun φ : Fin m → G ↦ relSet φ = E) ⊆
          (Finset.univ.filter fun φ : Fin m → G ↦ ∀ e ∈ E, subsetSum φ e = 0) := by
        intro φ hφ
        have hEq := (Finset.mem_filter.mp hφ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦ ?_⟩
        rw [← hEq] at he
        exact (Finset.mem_filter.mp he).2
      have h1 : (Finset.univ.filter fun φ : Fin m → G ↦ relSet φ = E).card ≤ n ^ p :=
        le_trans (Finset.card_le_card hsub) hsol_le
      have h2 : E.card ^ ℓ ≤ n ^ (m - p) := by
        calc E.card ^ ℓ
            ≤ (2 ^ (m - p)) ^ ℓ := Nat.pow_le_pow_left hE_le ℓ
          _ = (2 ^ ℓ) ^ (m - p) := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ n ^ (m - p) := Nat.pow_le_pow_left hℓ (m - p)
      calc (Finset.univ.filter fun φ : Fin m → G ↦ relSet φ = E).card * E.card ^ ℓ
          ≤ n ^ p * n ^ (m - p) := Nat.mul_le_mul h1 h2
        _ = n ^ (p + (m - p)) := (pow_add n p (m - p)).symm
        _ = n ^ m := by rw [Nat.add_sub_of_le hpm]
    calc ∑ E : Finset (Fin m → Bool),
            (Finset.univ.filter fun φ : Fin m → G ↦ relSet φ = E).card * E.card ^ ℓ
        ≤ ∑ _E : Finset (Fin m → Bool), n ^ m := Finset.sum_le_sum fun E _ ↦ hterm_le E
      _ = 2 ^ (2 ^ m) * n ^ m := by
            simp [Fintype.card_finset, Fintype.card_bool, Fintype.card_fin]
  have hle_sum : (∑ φ : Fin m → G, if ∑ i : Fin m, φ i = 0 then (relSet φ).card ^ ℓ else 0) ≤
      ∑ φ : Fin m → G, (relSet φ).card ^ ℓ := by
    apply Finset.sum_le_sum; intro φ _
    split_ifs <;> omega
  have hfinal : n ^ m * (∑ v : Fin ℓ → G, ∑ g : G, (tupleRep v g) ^ m) ≤
      n ^ m * (n ^ (ℓ + 1) * 2 ^ (2 ^ m)) := by
    calc n ^ m * (∑ v : Fin ℓ → G, ∑ g : G, (tupleRep v g) ^ m)
        = n ^ (ℓ + 1) * ∑ φ : Fin m → G,
            if ∑ i : Fin m, φ i = 0 then (relSet φ).card ^ ℓ else 0 := hidentN
      _ ≤ n ^ (ℓ + 1) * (2 ^ (2 ^ m) * n ^ m) :=
            Nat.mul_le_mul_left _ (le_trans hle_sum hbound)
      _ = n ^ m * (n ^ (ℓ + 1) * 2 ^ (2 ^ m)) := by ring
  exact Nat.le_of_mul_le_mul_left hfinal (pow_pos hn_pos m)

/-! ### Markov corollary for Lemma 3: tail bound on `max_g tupleRep v g` -/

/-- Markov inequality applied to Lemma 2: for any `B > 0` and `m : ℕ` and `2 ^ ℓ ≤ |G|`,
`#{v : Fin ℓ → G | ∃ g, (tupleRep v g : ℝ) > B} ≤ |G| ^ (ℓ + 1) * 2 ^ (2 ^ m) / B ^ m`. -/
lemma lemma3_markov {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {ℓ : ℕ} (hℓ : 2 ^ ℓ ≤ Fintype.card G) (m : ℕ) {B : ℝ} (hB : 0 < B) :
    ((Finset.univ.filter fun v : Fin ℓ → G ↦ ∃ g : G, B < (tupleRep v g : ℝ)).card : ℝ) ≤
      (Fintype.card G : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (2 ^ m) / B ^ m := by
  classical
  let bad := Finset.univ.filter fun v : Fin ℓ → G ↦ ∃ g : G, B < (tupleRep v g : ℝ)
  have hBpow_pos : (0 : ℝ) < B ^ m := pow_pos hB m
  rw [le_div_iff₀ hBpow_pos]
  have h2 : (∑ v : Fin ℓ → G, ∑ g : G, (tupleRep v g : ℝ) ^ m) ≤
      (Fintype.card G : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (2 ^ m) := by
    exact_mod_cast lemma2_moment (G := G) hℓ m
  have h1 : (bad.card : ℝ) * B ^ m ≤ ∑ v : Fin ℓ → G, ∑ g : G, (tupleRep v g : ℝ) ^ m := by
    calc (bad.card : ℝ) * B ^ m
        = ∑ _v ∈ bad, B ^ m := by simp
      _ ≤ ∑ v ∈ bad, ∑ g : G, (tupleRep v g : ℝ) ^ m := by
            apply Finset.sum_le_sum; intro v hv
            obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hv).2
            calc B ^ m ≤ (tupleRep v g : ℝ) ^ m := pow_le_pow_left₀ hB.le hg.le m
              _ ≤ ∑ g' : G, (tupleRep v g' : ℝ) ^ m :=
                    Finset.single_le_sum (f := fun g' : G ↦ (tupleRep v g' : ℝ) ^ m)
                      (fun _ _ ↦ by positivity) (Finset.mem_univ g)
      _ ≤ ∑ v : Fin ℓ → G, ∑ g : G, (tupleRep v g : ℝ) ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  exact le_trans h1 h2

end JSP000984
