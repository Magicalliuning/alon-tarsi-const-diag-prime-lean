module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.NumberTheory.Wilson
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/--
A latin square of order `n` is an `n × n` matrix with entries in `Fin n` such that each symbol
appears exactly once in every row and exactly once in every column.
-/
structure LatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  /-- Each row is a permutation of `Fin n`. -/
  row_injective : ∀ i, Function.Injective (mat i)
  /-- Each column is a permutation of `Fin n`. -/
  col_injective : ∀ j, Function.Injective (mat.transpose j)

namespace EvenOddLatinSquares

variable {n : ℕ}

/-- The `i`-th row of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def rowPerm (L : LatinSquare n) (i : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat i) (Finite.injective_iff_bijective.mp (L.row_injective i))

/-- The `j`-th column of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def colPerm (L : LatinSquare n) (j : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat.transpose j) (Finite.injective_iff_bijective.mp (L.col_injective j))

/-- The sign of a latin square: the product of the signs of all its rows and all its columns. -/
noncomputable def sign (L : LatinSquare n) : ℤˣ :=
  (∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j)

end EvenOddLatinSquares

namespace AlonTarsiConstDiagPrime

open EvenOddLatinSquares

private lemma latinSquare_ext {n : ℕ} {L₁ L₂ : LatinSquare n} (h : L₁.mat = L₂.mat) :
    L₁ = L₂ := by
  cases L₁
  cases L₂
  congr

private lemma finite_latinSquare (n : ℕ) : Finite (LatinSquare n) :=
  Finite.of_injective (fun L : LatinSquare n => L.mat) (fun _ _ h => latinSquare_ext h)

private lemma units_int_sq (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private lemma units_int_pow_odd {p : ℕ} (hp : Odd p) (u : ℤˣ) : u ^ p = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · ext
    simp [hp.neg_one_pow]

private lemma case_two :
    Nat.card {L : LatinSquare 2 // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare 2 // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} := by
  have hsym : ∀ L : LatinSquare 2, (∃ c, ∀ i, L.mat i i = c) → sign L = 1 := by
    rintro L ⟨c, hc⟩
    have htr : L.mat.transpose = L.mat := by
      funext i j
      fin_cases i <;> fin_cases j
      · rfl
      · have h01 : L.mat 0 1 ≠ c := by
          intro heq
          have := L.row_injective 0 (heq.trans (hc 0).symm)
          exact absurd this (by decide)
        have h10 : L.mat 1 0 ≠ c := by
          intro heq
          have := L.col_injective 0 (heq.trans (hc 0).symm)
          exact absurd this (by decide)
        change L.mat 1 0 = L.mat 0 1
        generalize ha : L.mat 1 0 = a at h10 ⊢
        generalize hb : L.mat 0 1 = b at h01 ⊢
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
      · have h01 : L.mat 0 1 ≠ c := by
          intro heq
          have := L.row_injective 0 (heq.trans (hc 0).symm)
          exact absurd this (by decide)
        have h10 : L.mat 1 0 ≠ c := by
          intro heq
          have := L.col_injective 0 (heq.trans (hc 0).symm)
          exact absurd this (by decide)
        change L.mat 0 1 = L.mat 1 0
        generalize ha : L.mat 1 0 = a at h10 ⊢
        generalize hb : L.mat 0 1 = b at h01 ⊢
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
      · rfl
    have hcol : ∀ j : Fin 2, colPerm L j = rowPerm L j := by
      intro j
      apply Equiv.ext
      intro i
      change L.mat.transpose j i = L.mat j i
      rw [htr]
    simp only [sign, hcol]
    exact units_int_sq _
  have hempty : IsEmpty {L : LatinSquare 2 // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} := by
    refine ⟨fun ⟨L, hdiag, hodd⟩ => ?_⟩
    have heven := hsym L hdiag
    rw [heven] at hodd
    exact absurd hodd (by decide)
  have : Finite (LatinSquare 2) := finite_latinSquare 2
  let L₀ : LatinSquare 2 :=
    { mat := fun i j => i + j
      row_injective := fun i a b hab => by
        fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
      col_injective := fun j a b hab => by
        change a + j = b + j at hab
        fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all }
  have hL₀_diag : ∃ c, ∀ i, L₀.mat i i = c := ⟨0, fun i => by fin_cases i <;> decide⟩
  have hne : Nonempty {L : LatinSquare 2 // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} :=
    ⟨⟨L₀, hL₀_diag, hsym L₀ hL₀_diag⟩⟩
  have hpos : 0 < Nat.card {L : LatinSquare 2 // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} :=
    Nat.card_pos
  let _ : Fintype {L : LatinSquare 2 // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} :=
    Fintype.ofFinite _
  have hzero : Nat.card {L : LatinSquare 2 // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} = 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  omega

private def zEquiv (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := by
    ext
    exact ZMod.val_natCast_of_lt i.isLt
  right_inv x := ZMod.natCast_zmod_val x

private def addPerm (p : ℕ) [NeZero p] (g : ZMod p) : Equiv.Perm (Fin p) :=
  ((zEquiv p).trans (Equiv.addRight g)).trans (zEquiv p).symm

private lemma addPerm_zero (p : ℕ) [NeZero p] : addPerm p 0 = 1 := by
  apply Equiv.ext
  intro i
  simp [addPerm]

private lemma addPerm_add (p : ℕ) [NeZero p] (g₁ g₂ : ZMod p) :
    addPerm p (g₁ + g₂) = addPerm p g₂ * addPerm p g₁ := by
  apply Equiv.ext
  intro i
  simp [addPerm, add_assoc]

private lemma addPerm_pow (p : ℕ) [NeZero p] (g : ZMod p) (k : ℕ) :
    (addPerm p g) ^ k = addPerm p ((k : ZMod p) * g) := by
  induction k with
  | zero =>
    simp [addPerm_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← addPerm_add]
    congr 1
    push_cast
    ring

private lemma sign_addPerm {p : ℕ} [NeZero p] (hodd : Odd p) (g : ZMod p) :
    Equiv.Perm.sign (addPerm p g) = 1 := by
  have hpow : (addPerm p g) ^ p = 1 := by
    rw [addPerm_pow]
    simp [addPerm_zero]
  have hsp : (Equiv.Perm.sign (addPerm p g)) ^ p = 1 := by
    rw [← map_pow, hpow, map_one]
  rw [units_int_pow_odd hodd] at hsp
  exact hsp

private def permSymbols {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : LatinSquare n) : LatinSquare n where
  mat i j := σ (L.mat i j)
  row_injective i := σ.injective.comp (L.row_injective i)
  col_injective j := σ.injective.comp (L.col_injective j)

private lemma sign_permSymbols {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : LatinSquare n) :
    sign (permSymbols σ L) = sign L := by
  have hr : ∀ i, rowPerm (permSymbols σ L) i = σ * rowPerm L i := by
    intro i; apply Equiv.ext; intro j; rfl
  have hc : ∀ j, colPerm (permSymbols σ L) j = σ * colPerm L j := by
    intro j; apply Equiv.ext; intro i; rfl
  simp only [sign, hr, hc, map_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hsq : Equiv.Perm.sign σ ^ n * Equiv.Perm.sign σ ^ n = 1 := by
    rw [← mul_pow, units_int_sq, one_pow]
  calc
    (Equiv.Perm.sign σ ^ n * ∏ i, Equiv.Perm.sign (rowPerm L i)) *
        (Equiv.Perm.sign σ ^ n * ∏ j, Equiv.Perm.sign (colPerm L j)) =
      (Equiv.Perm.sign σ ^ n * Equiv.Perm.sign σ ^ n) *
        ((∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j)) := by
      ac_rfl
    _ = (∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j) := by
      rw [hsq, one_mul]

private lemma card_const_diag_eq {p : ℕ} (hp : p.Prime) (s : ℤˣ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = s} =
      p * Nat.card {L : LatinSquare p // (∀ i, L.mat i i = (zEquiv p).symm 0) ∧ sign L = s} := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let i0 : Fin p := ⟨0, hp.pos⟩
  let e : {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = s} ≃
      Fin p × {L : LatinSquare p // (∀ i, L.mat i i = (zEquiv p).symm 0) ∧ sign L = s} :=
    { toFun := fun ⟨L, hdiag, hs⟩ =>
        let c := L.mat i0 i0
        (c, ⟨permSymbols (addPerm p (-zEquiv p c)) L,
          fun i => by
            rcases hdiag with ⟨c', hc'⟩
            have hcc : c = c' := hc' i0
            change addPerm p (-zEquiv p c) (L.mat i i) = (zEquiv p).symm 0
            rw [hc' i, ← hcc]
            simp [addPerm],
          by rw [sign_permSymbols, hs]⟩)
      invFun := fun ⟨c, ⟨L, h0, hs⟩⟩ =>
        ⟨permSymbols (addPerm p (zEquiv p c)) L,
          ⟨c, fun i => by
            change addPerm p (zEquiv p c) (L.mat i i) = c
            rw [h0 i]
            simp [addPerm]⟩,
          by rw [sign_permSymbols, hs]⟩
      left_inv := fun ⟨L, _, _⟩ => by
        apply Subtype.ext
        apply latinSquare_ext
        funext i j
        change addPerm p (zEquiv p (L.mat i0 i0))
          (addPerm p (-zEquiv p (L.mat i0 i0)) (L.mat i j)) = L.mat i j
        simp [addPerm]
      right_inv := fun ⟨c, ⟨L, h0, _⟩⟩ => by
        have hdiag0 : (permSymbols (addPerm p (zEquiv p c)) L).mat i0 i0 = c := by
          change addPerm p (zEquiv p c) (L.mat i0 i0) = c
          rw [h0 i0]
          simp [addPerm]
        refine Prod.ext hdiag0 ?_
        apply Subtype.ext
        apply latinSquare_ext
        funext i j
        dsimp only
        rw [hdiag0]
        change addPerm p (-zEquiv p c) (addPerm p (zEquiv p c) (L.mat i j)) = L.mat i j
        simp [addPerm] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_modEq_fixed_of_zmod_prime {p : ℕ} [Fact p.Prime] {X : Type*} [Fintype X]
    (act : ZMod p → X → X)
    (hzero : ∀ x, act 0 x = x)
    (hadd : ∀ g₁ g₂ x, act (g₁ + g₂) x = act g₁ (act g₂ x)) :
    (Nat.card X : ZMod p) =
      (Nat.card {x : X // ∀ g : ZMod p, act g x = x} : ZMod p) := by
  classical
  let Fix := {x : X // ∀ g : ZMod p, act g x = x}
  let NonFix := {x : X // ¬ ∀ g : ZMod p, act g x = x}
  have hsplit : Fintype.card X = Fintype.card Fix + Fintype.card NonFix := by
    let e : X ≃ Fix ⊕ NonFix :=
      { toFun := fun x => if h : ∀ g, act g x = x then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
        invFun := fun s => match s with | Sum.inl y => y.1 | Sum.inr y => y.1
        left_inv := fun x => by by_cases h : ∀ g, act g x = x <;> simp [h]
        right_inv := fun s => by
          cases s with
          | inl y => simp [y.2]
          | inr y => simp [y.2] }
    rw [Fintype.card_congr e, Fintype.card_sum]
  have hact_nonfix : ∀ (g : ZMod p) (x : NonFix), ¬ ∀ h : ZMod p, act h (act g x.1) = act g x.1 := by
    intro g x hfix
    apply x.2
    intro h
    have h1 := hfix h
    have h2 := congrArg (act (-g)) h1
    rw [← hadd, ← hadd, ← hadd] at h2
    have heq1 : -g + h + g = h := by ring
    have heq2 : -g + g = 0 := by ring
    rw [heq1, heq2, hzero] at h2
    exact h2
  have hinj_nonfix : ∀ (x : NonFix), Function.Injective (fun g : ZMod p => act g x.1) := by
    intro x g₁ g₂ hEq
    by_contra hne
    have hdiff_ne : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hne
    have hfix_diff : act (g₁ - g₂) x.1 = x.1 := by
      have h1 := congrArg (act (-g₂)) hEq
      rw [← hadd, ← hadd] at h1
      have he1 : -g₂ + g₁ = g₁ - g₂ := by ring
      have he2 : -g₂ + g₂ = 0 := by ring
      rw [he1, he2, hzero] at h1
      exact h1
    have hfix_nat : ∀ k : ℕ, act ((k : ZMod p) * (g₁ - g₂)) x.1 = x.1 := by
      intro k
      induction k with
      | zero => simp [hzero]
      | succ k ih =>
        have hk : (((k + 1 : ℕ) : ZMod p) * (g₁ - g₂)) = (g₁ - g₂) + (k : ZMod p) * (g₁ - g₂) := by
          push_cast; ring
        rw [hk, hadd, ih, hfix_diff]
    apply x.2
    intro h
    let q : ZMod p := h * (g₁ - g₂)⁻¹
    have hq : ((q.val : ZMod p) * (g₁ - g₂)) = h := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hdiff_ne, mul_one]
    rw [← hq]
    exact hfix_nat q.val
  let S : Setoid NonFix :=
    { r := fun x y => ∃ g : ZMod p, act g x.1 = y.1
      iseqv :=
        { refl := fun x => ⟨0, hzero x.1⟩
          symm := fun ⟨g, hg⟩ => ⟨-g, by rw [← hg, ← hadd, neg_add_cancel, hzero]⟩
          trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ + g₁, by rw [hadd, h₁, h₂]⟩ } }
  have hdvd : p ∣ Fintype.card NonFix := by
    have hsum : Fintype.card NonFix =
        ∑ q : Quotient S, (Finset.univ.filter (fun x : NonFix => Quotient.mk S x = q)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (f := Quotient.mk S)
        (fun x _ => Finset.mem_univ _)
    have hfiber : ∀ q : Quotient S,
        (Finset.univ.filter (fun x : NonFix => Quotient.mk S x = q)).card = p := by
      intro q
      induction q using Quotient.ind with
      | _ x₀ =>
        let f : ZMod p → {x : NonFix // Quotient.mk S x = Quotient.mk S x₀} :=
          fun g => ⟨⟨act g x₀.1, hact_nonfix g x₀⟩, Quotient.sound ⟨-g, by
            rw [← hadd, neg_add_cancel, hzero]⟩⟩
        have hbij : Function.Bijective f := by
          constructor
          · intro g₁ g₂ hEq
            have hval : act g₁ x₀.1 = act g₂ x₀.1 := congrArg (fun z => z.1.1) hEq
            exact hinj_nonfix x₀ hval
          · rintro ⟨y, hy⟩
            have hr : S.r y x₀ := Quotient.exact hy
            rcases hr with ⟨g, hg⟩
            refine ⟨-g, ?_⟩
            apply Subtype.ext
            apply Subtype.ext
            change act (-g) x₀.1 = y.1
            rw [← hg, ← hadd, neg_add_cancel, hzero]
        have hcard : Fintype.card {x : NonFix // Quotient.mk S x = Quotient.mk S x₀} =
            Fintype.card (ZMod p) := (Fintype.card_of_bijective hbij).symm
        rw [Fintype.card_subtype] at hcard
        rw [hcard, ZMod.card]
    rw [hsum]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact dvd_mul_left p _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsplit]
  push_cast
  rcases hdvd with ⟨k, hk⟩
  rw [hk]
  push_cast
  simp [Fix]

private def diagAct (p : ℕ) [NeZero p] (g : ZMod p) (L : LatinSquare p) : LatinSquare p where
  mat i j := L.mat (addPerm p g i) (addPerm p g j)
  row_injective i := (L.row_injective (addPerm p g i)).comp (addPerm p g).injective
  col_injective j := (L.col_injective (addPerm p g j)).comp (addPerm p g).injective

private lemma diagAct_zero (p : ℕ) [NeZero p] (L : LatinSquare p) : diagAct p 0 L = L := by
  apply latinSquare_ext
  funext i j
  simp [diagAct, addPerm_zero]

private lemma diagAct_add (p : ℕ) [NeZero p] (g₁ g₂ : ZMod p) (L : LatinSquare p) :
    diagAct p (g₁ + g₂) L = diagAct p g₁ (diagAct p g₂ L) := by
  apply latinSquare_ext
  funext i j
  change L.mat (addPerm p (g₁ + g₂) i) (addPerm p (g₁ + g₂) j) =
    L.mat (addPerm p g₂ (addPerm p g₁ i)) (addPerm p g₂ (addPerm p g₁ j))
  rw [addPerm_add]
  rfl

private lemma sign_diagAct {p : ℕ} [NeZero p] (hodd : Odd p) (g : ZMod p) (L : LatinSquare p) :
    sign (diagAct p g L) = sign L := by
  have hr : ∀ i, rowPerm (diagAct p g L) i = rowPerm L (addPerm p g i) * addPerm p g := by
    intro i; apply Equiv.ext; intro j; rfl
  have hc : ∀ j, colPerm (diagAct p g L) j = colPerm L (addPerm p g j) * addPerm p g := by
    intro j; apply Equiv.ext; intro i; rfl
  have hrow_prod : ∏ i, Equiv.Perm.sign (rowPerm (diagAct p g L) i) =
      ∏ i, Equiv.Perm.sign (rowPerm L i) := by
    simp only [hr, map_mul, sign_addPerm hodd g, mul_one]
    exact Equiv.prod_comp (addPerm p g) (fun i => Equiv.Perm.sign (rowPerm L i))
  have hcol_prod : ∏ j, Equiv.Perm.sign (colPerm (diagAct p g L) j) =
      ∏ j, Equiv.Perm.sign (colPerm L j) := by
    simp only [hc, map_mul, sign_addPerm hodd g, mul_one]
    exact Equiv.prod_comp (addPerm p g) (fun j => Equiv.Perm.sign (colPerm L j))
  simp only [sign, hrow_prod, hcol_prod]

private def negPerm (p : ℕ) [NeZero p] : Equiv.Perm (Fin p) :=
  ((zEquiv p).trans (Equiv.neg (ZMod p))).trans (zEquiv p).symm

private lemma case_odd_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (LatinSquare p) := finite_latinSquare p
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [card_const_diag_eq hp 1, card_const_diag_eq hp (-1)]
  intro hEq
  have hcard_eq :
      Nat.card {L : LatinSquare p // (∀ i, L.mat i i = (zEquiv p).symm 0) ∧ sign L = 1} =
        Nat.card {L : LatinSquare p // (∀ i, L.mat i i = (zEquiv p).symm 0) ∧ sign L = -1} :=
    Nat.eq_of_mul_eq_mul_left hp.pos hEq
  let Even0 := {L : LatinSquare p // (∀ i, L.mat i i = (zEquiv p).symm 0) ∧ sign L = 1}
  let Odd0 := {L : LatinSquare p // (∀ i, L.mat i i = (zEquiv p).symm 0) ∧ sign L = -1}
  let _ : Fintype Even0 := Fintype.ofFinite Even0
  let _ : Fintype Odd0 := Fintype.ofFinite Odd0
  let actE : ZMod p → Even0 → Even0 := fun g ⟨L, h0, hs⟩ =>
    ⟨diagAct p g L, fun i => h0 (addPerm p g i), by rw [sign_diagAct hodd g L, hs]⟩
  let actO : ZMod p → Odd0 → Odd0 := fun g ⟨L, h0, hs⟩ =>
    ⟨diagAct p g L, fun i => h0 (addPerm p g i), by rw [sign_diagAct hodd g L, hs]⟩
  have hE_mod : (Nat.card Even0 : ZMod p) =
      (Nat.card {x : Even0 // ∀ g : ZMod p, actE g x = x} : ZMod p) :=
    card_modEq_fixed_of_zmod_prime actE
      (fun ⟨L, _, _⟩ => Subtype.ext (diagAct_zero p L))
      (fun g₁ g₂ ⟨L, _, _⟩ => Subtype.ext (diagAct_add p g₁ g₂ L))
  have hO_mod : (Nat.card Odd0 : ZMod p) =
      (Nat.card {x : Odd0 // ∀ g : ZMod p, actO g x = x} : ZMod p) :=
    card_modEq_fixed_of_zmod_prime actO
      (fun ⟨L, _, _⟩ => Subtype.ext (diagAct_zero p L))
      (fun g₁ g₂ ⟨L, _, _⟩ => Subtype.ext (diagAct_add p g₁ g₂ L))
  have hsign_fixed : ∀ (L : LatinSquare p), (∀ i, L.mat i i = (zEquiv p).symm 0) →
      (∀ g : ZMod p, diagAct p g L = L) → sign L = Equiv.Perm.sign (negPerm p) := by
    intro L h0 hfix
    let f : Equiv.Perm (Fin p) := rowPerm L ((zEquiv p).symm 0)
    have hmat : ∀ i j : Fin p, L.mat i j = f ((zEquiv p).symm (zEquiv p j - zEquiv p i)) := by
      intro i j
      have hg := congrArg (fun M : LatinSquare p => M.mat i j) (hfix (-zEquiv p i))
      change L.mat (addPerm p (-zEquiv p i) i) (addPerm p (-zEquiv p i) j) = L.mat i j at hg
      have hi : addPerm p (-zEquiv p i) i = (zEquiv p).symm 0 := by
        simp [addPerm]
      have hj : addPerm p (-zEquiv p i) j = (zEquiv p).symm (zEquiv p j - zEquiv p i) := by
        simp [addPerm, sub_eq_add_neg]
      rw [hi, hj] at hg
      exact hg.symm
    have hr : ∀ i : Fin p, rowPerm L i = f * addPerm p (-zEquiv p i) := by
      intro i; apply Equiv.ext; intro j
      change L.mat i j = f (addPerm p (-zEquiv p i) j)
      rw [hmat i j]
      simp [addPerm, sub_eq_add_neg]
    have hc : ∀ j : Fin p, colPerm L j = f * addPerm p (zEquiv p j) * negPerm p := by
      intro j; apply Equiv.ext; intro i
      change L.mat i j = f (addPerm p (zEquiv p j) (negPerm p i))
      rw [hmat i j]
      simp [addPerm, negPerm, sub_eq_add_neg, add_comm]
    have hrow_p : ∏ i : Fin p, Equiv.Perm.sign (rowPerm L i) = Equiv.Perm.sign f := by
      simp only [hr, map_mul, sign_addPerm hodd, mul_one, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      exact units_int_pow_odd hodd _
    have hcol_p : ∏ j : Fin p, Equiv.Perm.sign (colPerm L j) =
        Equiv.Perm.sign f * Equiv.Perm.sign (negPerm p) := by
      simp only [hc, map_mul, sign_addPerm hodd, mul_one, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      exact units_int_pow_odd hodd _
    rw [sign, hrow_p, hcol_p, ← mul_assoc, units_int_sq, one_mul]
  let FixU := {L : LatinSquare p // (∀ i, L.mat i i = (zEquiv p).symm 0) ∧
    ∀ g : ZMod p, diagAct p g L = L}
  let _ : Fintype FixU := Fintype.ofFinite FixU
  have hcard_FixU : Nat.card FixU = Nat.factorial (p - 1) := by
    let P0 := {f : Equiv.Perm (Fin p) // f ((zEquiv p).symm 0) = (zEquiv p).symm 0}
    let e1 : FixU ≃ P0 :=
      { toFun := fun ⟨L, h0, _⟩ => ⟨rowPerm L ((zEquiv p).symm 0), h0 _⟩
        invFun := fun ⟨f, hf⟩ =>
          ⟨{ mat := fun i j => f ((zEquiv p).symm (zEquiv p j - zEquiv p i))
             row_injective := fun i a b hab => by
               have h1 := (zEquiv p).symm.injective (f.injective hab)
               exact (zEquiv p).injective (sub_left_inj.mp h1)
             col_injective := fun j a b hab => by
               change f ((zEquiv p).symm (zEquiv p j - zEquiv p a)) =
                 f ((zEquiv p).symm (zEquiv p j - zEquiv p b)) at hab
               have h1 := (zEquiv p).symm.injective (f.injective hab)
               exact (zEquiv p).injective (sub_right_inj.mp h1) },
            fun i => by simp [hf],
            fun g => by
              apply latinSquare_ext
              funext i j
              change f ((zEquiv p).symm (zEquiv p (addPerm p g j) - zEquiv p (addPerm p g i))) =
                f ((zEquiv p).symm (zEquiv p j - zEquiv p i))
              simp [addPerm] ⟩
        left_inv := fun ⟨L, _, hfix⟩ => by
          apply Subtype.ext
          apply latinSquare_ext
          funext i j
          have hg := congrArg (fun M : LatinSquare p => M.mat i j) (hfix (-zEquiv p i))
          change L.mat (addPerm p (-zEquiv p i) i) (addPerm p (-zEquiv p i) j) = L.mat i j at hg
          have hi : addPerm p (-zEquiv p i) i = (zEquiv p).symm 0 := by simp [addPerm]
          have hj : addPerm p (-zEquiv p i) j = (zEquiv p).symm (zEquiv p j - zEquiv p i) := by
            simp [addPerm, sub_eq_add_neg]
          rw [hi, hj] at hg
          exact hg
        right_inv := fun ⟨f, _⟩ => by
          apply Subtype.ext
          apply Equiv.ext
          intro j
          change f ((zEquiv p).symm (zEquiv p j - zEquiv p ((zEquiv p).symm 0))) = f j
          simp }
    let e2 : P0 ≃ Equiv.Perm {x : Fin p // x ≠ (zEquiv p).symm 0} :=
      { toFun := fun ⟨f, hf⟩ =>
          { toFun := fun ⟨x, hx⟩ => ⟨f x, fun hfx => hx (f.injective (hfx.trans hf.symm))⟩
            invFun := fun ⟨x, hx⟩ => ⟨f.symm x, fun hfx => hx (by
              have := congrArg f hfx
              simpa [hf] using this)⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (f.symm_apply_apply x)
            right_inv := fun ⟨x, _⟩ => Subtype.ext (f.apply_symm_apply x) }
        invFun := fun g =>
          ⟨{ toFun := fun x => if hx : x = (zEquiv p).symm 0 then (zEquiv p).symm 0 else (g ⟨x, hx⟩).1
             invFun := fun x => if hx : x = (zEquiv p).symm 0 then (zEquiv p).symm 0 else (g.symm ⟨x, hx⟩).1
             left_inv := fun x => by
               by_cases hx : x = (zEquiv p).symm 0
               · simp [hx]
               · simp only [hx, ↓reduceDIte]
                 have hgne : (g ⟨x, hx⟩).1 ≠ (zEquiv p).symm 0 := (g ⟨x, hx⟩).2
                 simp [hgne]
             right_inv := fun x => by
               by_cases hx : x = (zEquiv p).symm 0
               · simp [hx]
               · simp only [hx, ↓reduceDIte]
                 have hgne : (g.symm ⟨x, hx⟩).1 ≠ (zEquiv p).symm 0 := (g.symm ⟨x, hx⟩).2
                 simp [hgne] },
           by simp⟩
        left_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext
          apply Equiv.ext
          intro x
          by_cases hx : x = (zEquiv p).symm 0
          · simp [hx, hf]
          · simp [hx]
        right_inv := fun g => by
          apply Equiv.ext
          rintro ⟨x, hx⟩
          simp [hx] }
    rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hmod_EO : (Nat.card {x : Even0 // ∀ g : ZMod p, actE g x = x} : ZMod p) =
      (Nat.card {x : Odd0 // ∀ g : ZMod p, actO g x = x} : ZMod p) := by
    rw [← hE_mod, ← hO_mod, hcard_eq]
  have hwilson : ((Nat.factorial (p - 1) : ℕ) : ZMod p) ≠ 0 := by
    rw [ZMod.wilsons_lemma p]
    exact neg_ne_zero.mpr one_ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign (negPerm p)) with hs1 | hsm1
  · have hfixE : Nat.card {x : Even0 // ∀ g : ZMod p, actE g x = x} = Nat.card FixU := by
      refine Nat.card_congr
        { toFun := fun ⟨⟨L, h0, _⟩, hfix⟩ =>
            ⟨L, h0, fun g => congrArg Subtype.val (hfix g)⟩
          invFun := fun ⟨L, h0, hfix⟩ =>
            ⟨⟨L, h0, by rw [hsign_fixed L h0 hfix, hs1]⟩, fun g => Subtype.ext (hfix g)⟩
          left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
    have hfixO_empty : IsEmpty {x : Odd0 // ∀ g : ZMod p, actO g x = x} := by
      refine ⟨fun ⟨⟨L, h0, hs⟩, hfix⟩ => ?_⟩
      have h1 := hsign_fixed L h0 (fun g => congrArg Subtype.val (hfix g))
      rw [hs, hs1] at h1
      exact absurd h1 (by decide)
    have hfixO_zero : Nat.card {x : Odd0 // ∀ g : ZMod p, actO g x = x} = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    rw [hfixE, hcard_FixU, hfixO_zero] at hmod_EO
    simp only [Nat.cast_zero] at hmod_EO
    exact hwilson hmod_EO
  · have hfixO : Nat.card {x : Odd0 // ∀ g : ZMod p, actO g x = x} = Nat.card FixU := by
      refine Nat.card_congr
        { toFun := fun ⟨⟨L, h0, _⟩, hfix⟩ =>
            ⟨L, h0, fun g => congrArg Subtype.val (hfix g)⟩
          invFun := fun ⟨L, h0, hfix⟩ =>
            ⟨⟨L, h0, by rw [hsign_fixed L h0 hfix, hsm1]⟩, fun g => Subtype.ext (hfix g)⟩
          left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
    have hfixE_empty : IsEmpty {x : Even0 // ∀ g : ZMod p, actE g x = x} := by
      refine ⟨fun ⟨⟨L, h0, hs⟩, hfix⟩ => ?_⟩
      have h1 := hsign_fixed L h0 (fun g => congrArg Subtype.val (hfix g))
      rw [hs, hsm1] at h1
      exact absurd h1 (by decide)
    have hfixE_zero : Nat.card {x : Even0 // ∀ g : ZMod p, actE g x = x} = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    rw [hfixO, hcard_FixU, hfixE_zero] at hmod_EO
    simp only [Nat.cast_zero] at hmod_EO
    exact hwilson hmod_EO.symm

theorem const_diag_prime_proof (p : ℕ) (hp : p.Prime) :
    Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} := by
  by_cases hp2 : p = 2
  · subst hp2
    exact case_two
  · exact case_odd_prime p hp hp2

end AlonTarsiConstDiagPrime
