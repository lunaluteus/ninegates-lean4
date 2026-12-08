/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Classification.Boundary
public import Ninegates.Congruence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Splitting at a missing rank

No meld can cross a missing rank. This constrains the possible draws and pairs on either
side of that rank, as in the Interior Positivity section of *Beyond Nine Gates*.
-/

namespace Ninegates

variable {n : ℕ} {c : Hand n} {k : Rank n}

/-- Retain the multiplicities at ranks passing a decidable test. -/
@[expose] public def Hand.restrict (test : Rank n → Prop) [DecidablePred test] :
    Hand n →+ Hand n where
  toFun c i := if test i then c i else 0
  map_zero' := by
    funext i
    simp
  map_add' c d := by
    funext i
    by_cases h : test i <;> simp [h]

@[simp] public theorem Hand.restrict_apply (test : Rank n → Prop) [DecidablePred test]
    (c : Hand n) (i : Rank n) :
    restrict test c i = if test i then c i else 0 := rfl

@[simp] public theorem Hand.restrict_tile (test : Rank n → Prop) [DecidablePred test]
    (i : Rank n) : restrict test (tile i) = if test i then tile i else 0 := by
  funext j
  by_cases hji : j = i <;> by_cases hi : test i <;> simp [hji, hi]

@[simp] public theorem Hand.restrict_pair (test : Rank n → Prop) [DecidablePred test]
    (i : Rank n) : restrict test (pair i) = if test i then pair i else 0 := by
  simp only [pair, map_nsmul, restrict_tile]
  by_cases hi : test i <;> simp [hi]

/-- The portion of a hand strictly to the left of a rank. -/
public abbrev Hand.leftOf (c : Hand n) (k : Rank n) : Hand n :=
  restrict (fun i ↦ i < k) c

/-- The portion of a hand strictly to the right of a rank. -/
public abbrev Hand.rightOf (c : Hand n) (k : Rank n) : Hand n :=
  restrict (fun i ↦ k < i) c

private theorem seqAt_restrict (σ : SeqStart n → ℤ) (test : ℕ → Prop)
    [DecidablePred test] (j : ℕ) :
    seqAt (fun s : SeqStart n ↦ if test (s.val + 1) then σ s else 0) j =
      if test j then seqAt σ j else 0 := by
  cases j with
  | zero => simp
  | succ j =>
    by_cases hj : j < 3 * n - 2
    · simp [seqAt, hj]
    · simp [seqAt, hj]

private theorem seqAt_zero_of_hand_zero {p : MeldPlacement n} (hp : p.Nonneg)
    (hk : p.hand k = 0) {j : ℕ} (hj : j ≤ k.number) (hj' : k.number ≤ j + 2) :
    seqAt p.seq j = 0 := by
  have he := p.hand_apply k
  have h0 := seqAt_nonneg hp.1 k.number
  have h1 := seqAt_nonneg hp.1 (k.number - 1)
  have h2 := seqAt_nonneg hp.1 (k.number - 2)
  have ht : 0 ≤ p.trip k := hp.2 k
  obtain rfl | rfl | rfl : j = k.number ∨ j = k.number - 1 ∨ j = k.number - 2 := by
    omega
  all_goals omega

private theorem MeldPlacement.meldable_restrict_of_zero {p : MeldPlacement n}
    (hp : p.Nonneg) (hk : p.hand k = 0) (test : ℕ → Prop) [DecidablePred test]
    (hcross : ∀ j i : ℕ, j ≤ i → i ≤ j + 2 →
      (test j ↔ test i) ∨ j ≤ k.number ∧ k.number ≤ j + 2) :
    Meldable (Hand.restrict (fun i ↦ test i.number) p.hand) := by
  let q : MeldPlacement n :=
    ⟨fun i ↦ if test (i.val + 1) then p.seq i else 0,
      fun i ↦ if test i.number then p.trip i else 0⟩
  refine ⟨q, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · dsimp [q]
    split
    · exact hp.1 i
    · rfl
  · dsimp [q]
    split
    · exact hp.2 i
    · rfl
  · funext i
    rw [MeldPlacement.hand_apply, Hand.restrict_apply, MeldPlacement.hand_apply]
    have hco (j : ℕ) (hj : j ≤ i.number) (hj' : i.number ≤ j + 2) :
        (if test j then seqAt p.seq j else 0) =
          if test i.number then seqAt p.seq j else 0 := by
      rcases hcross j i.number hj hj' with he | ⟨hl, hr⟩
      · simp [he]
      · simp [seqAt_zero_of_hand_zero hp hk hl hr]
    dsimp only [q]
    rw [seqAt_restrict, seqAt_restrict, seqAt_restrict,
      hco (i.number - 1) (by omega) (by omega),
      hco (i.number - 2) (by omega) (by omega)]
    by_cases hi : test i.number <;> simp [hi]

/-- A missing rank splits meldability into separate conditions on its two sides. -/
public theorem meldable_split (hk : c k = 0) :
    Meldable c ↔ Meldable (c.leftOf k) ∧ Meldable (c.rightOf k) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hlt (i j : Rank n) : i.number < j.number ↔ i < j := by
      simp only [Rank.number, Fin.lt_def, Nat.add_lt_add_iff_right]
    constructor
    · simpa only [Hand.leftOf, hlt] using
        MeldPlacement.meldable_restrict_of_zero hp hk (fun j ↦ j < k.number) (by
          intro j i hji hij
          by_cases hj : j < k.number <;> by_cases hi : i < k.number <;> simp [hj, hi]
          all_goals omega)
    · simpa only [Hand.rightOf, hlt] using
        MeldPlacement.meldable_restrict_of_zero hp hk (fun j ↦ k.number < j) (by
          intro j i hji hij
          by_cases hj : k.number < j <;> by_cases hi : k.number < i <;> simp [hj, hi]
          all_goals omega)
  · rintro ⟨hl, hr⟩
    have he : c.leftOf k + c.rightOf k = c := by
      funext i
      rcases lt_trichotomy i k with hil | rfl | hir
      · simp [hil, not_lt_of_gt hil]
      · simp [hk]
      · simp [hir, not_lt_of_gt hir]
    exact he ▸ hl.add hr

private theorem split_drawPair {i j : Rank n} (hk : c k = 0) (hi : i ≠ k)
    (h : DrawPair c i j) :
    j ≠ k ∧ Meldable ((c + Hand.tile i - Hand.pair j).leftOf k) ∧
      Meldable ((c + Hand.tile i - Hand.pair j).rightOf k) := by
  have hm : Meldable (c + Hand.tile i - Hand.pair j) := h
  have he : j ≠ k := by
    intro h'
    subst j
    have hn := hm.nonneg k
    simp [hk, Ne.symm hi] at hn
  have hz : (c + Hand.tile i - Hand.pair j) k = 0 := by
    simp [hk, Ne.symm hi, Ne.symm he]
  exact ⟨he, (meldable_split hz).1 hm⟩

private theorem drawPair_left_cases {i j : Rank n} (hk : c k = 0) (hi : i < k)
    (h : DrawPair c i j) :
    (j < k ∧ (c.leftOf k).size % 3 = 1 ∧ (c.rightOf k).size % 3 = 0) ∨
      (k < j ∧ (c.leftOf k).size % 3 = 2 ∧ (c.rightOf k).size % 3 = 2 ∧
        Meldable (c.leftOf k + Hand.tile i)) := by
  obtain ⟨hj, hl, hr⟩ := split_drawPair hk hi.ne h
  rcases lt_or_gt_of_ne hj with hj' | hj'
  · left
    have hls := hl.size_mod
    have hrs := hr.size_mod
    simp only [map_sub, map_add, Hand.restrict_tile, Hand.restrict_pair, hi, hj',
      not_lt_of_gt hi, not_lt_of_gt hj', ite_true, ite_false, add_zero, sub_zero,
      Hand.size_sub, Hand.size_add, Hand.size_tile, Hand.size_pair] at hls hrs
    exact ⟨hj', by dsimp only [Hand.leftOf]; omega, hrs⟩
  · right
    have hm : Meldable (c.leftOf k + Hand.tile i) := by
      simpa [map_sub, map_add, hi, not_lt_of_gt hj'] using hl
    have hls := hm.size_mod
    have hrs := hr.size_mod
    simp only [Hand.size_add, Hand.size_tile] at hls
    simp only [map_sub, map_add, Hand.restrict_tile, Hand.restrict_pair, hj',
      not_lt_of_gt hi, ite_true, ite_false, add_zero, Hand.size_sub, Hand.size_pair] at hrs
    exact ⟨hj', by omega, by dsimp only [Hand.rightOf]; omega, hm⟩

private theorem drawPair_right_cases {i j : Rank n} (hk : c k = 0) (hi : k < i)
    (h : DrawPair c i j) :
    (k < j ∧ (c.leftOf k).size % 3 = 0 ∧ (c.rightOf k).size % 3 = 1) ∨
      (j < k ∧ (c.leftOf k).size % 3 = 2 ∧ (c.rightOf k).size % 3 = 2 ∧
        Meldable (c.rightOf k + Hand.tile i)) := by
  obtain ⟨hj, hl, hr⟩ := split_drawPair hk hi.ne' h
  rcases lt_or_gt_of_ne hj with hj' | hj'
  · right
    have hm : Meldable (c.rightOf k + Hand.tile i) := by
      simpa [map_sub, map_add, hi, not_lt_of_gt hj'] using hr
    have hls := hl.size_mod
    have hrs := hm.size_mod
    simp only [map_sub, map_add, Hand.restrict_tile, Hand.restrict_pair, hj',
      not_lt_of_gt hi, ite_true, ite_false, add_zero, Hand.size_sub, Hand.size_pair] at hls
    simp only [Hand.size_add, Hand.size_tile] at hrs
    exact ⟨hj', by dsimp only [Hand.leftOf]; omega, by omega, hm⟩
  · left
    have hls := hl.size_mod
    have hrs := hr.size_mod
    simp only [map_sub, map_add, Hand.restrict_tile, Hand.restrict_pair, hi, hj',
      not_lt_of_gt hi, not_lt_of_gt hj', ite_true, ite_false, add_zero, sub_zero,
      Hand.size_sub, Hand.size_add, Hand.size_tile, Hand.size_pair] at hls hrs
    exact ⟨hj', hls, by dsimp only [Hand.rightOf]; omega⟩

/-- Draws on both sides of a missing rank force pairs on the opposite side and fix the
residue of every draw on each side. -/
public theorem waits_across_missing_rank {a b u v : Rank n} (hk : c k = 0)
    (ha : a < k) (hb : k < b) (hau : DrawPair c a u) (hbv : DrawPair c b v) :
    (c.leftOf k).size % 3 = 2 ∧ (c.rightOf k).size % 3 = 2 ∧
      (∀ {i j : Rank n}, i < k → DrawPair c i j →
        k < j ∧ Meldable (c.leftOf k + Hand.tile i) ∧
          ((c.leftOf k).rankSum + i.number) % 3 = 0) ∧
      (∀ {i j : Rank n}, k < i → DrawPair c i j →
        j < k ∧ Meldable (c.rightOf k + Hand.tile i) ∧
          ((c.rightOf k).rankSum + i.number) % 3 = 0) := by
  have ⟨hl, hr⟩ : (c.leftOf k).size % 3 = 2 ∧ (c.rightOf k).size % 3 = 2 := by
    rcases drawPair_left_cases hk ha hau with ⟨_, _, _⟩ | ⟨_, h1, h2, _⟩
    · rcases drawPair_right_cases hk hb hbv with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · exact ⟨h1, h2⟩
  refine ⟨hl, hr, ?_, ?_⟩
  · intro i j hi hij
    rcases drawPair_left_cases hk hi hij with ⟨_, _, _⟩ | ⟨hj, _, _, hm⟩
    · omega
    · exact ⟨hj, hm, by simpa using hm.rankSum_mod⟩
  · intro i j hi hij
    rcases drawPair_right_cases hk hi hij with ⟨_, _, _⟩ | ⟨hj, _, _, hm⟩
    · omega
    · exact ⟨hj, hm, by simpa using hm.rankSum_mod⟩

private theorem rank_eq_one_of_interior_and_missing {m : ℕ} (h : FullSidedWait c m)
    (hk : c k = 0) (hi : k.IsInterior) : n = 1 ∧ k.val = 1 := by
  have hkl : 0 < k.val := hi.1
  have hkr : k.val + 1 < 3 * n := hi.2
  let a : Rank n := ⟨0, by omega⟩
  let b : Rank n := ⟨3 * n - 1, by omega⟩
  have ha : a < k := by simpa [a, Fin.lt_def] using hkl
  have hb : k < b := by simp [b, Fin.lt_def]; omega
  obtain ⟨u, hau⟩ := h.draw a
  obtain ⟨v, hbv⟩ := h.draw b
  obtain ⟨_, _, hleft, hright⟩ := waits_across_missing_rank hk ha hb hau hbv
  obtain ⟨_, _, hla⟩ := hleft ha hau
  obtain ⟨_, _, hrb⟩ := hright hb hbv
  have hkl' : k.val ≤ 1 := by
    by_contra hn
    let a' : Rank n := ⟨1, by omega⟩
    have ha' : a' < k := by simp [a', Fin.lt_def]; omega
    obtain ⟨u', hau'⟩ := h.draw a'
    obtain ⟨_, _, hla'⟩ := hleft ha' hau'
    simp [Rank.number, a] at hla
    simp [Rank.number, a'] at hla'
    omega
  have hkr' : 3 * n ≤ k.val + 2 := by
    by_contra hn
    let b' : Rank n := ⟨3 * n - 2, by omega⟩
    have hb' : k < b' := by simp [b', Fin.lt_def]; omega
    obtain ⟨v', hbv'⟩ := h.draw b'
    obtain ⟨_, _, hrb'⟩ := hright hb' hbv'
    simp [Rank.number, b] at hrb
    simp [Rank.number, b'] at hrb'
    omega
  omega

/-- Every interior rank of a full-sided wait has positive multiplicity. -/
public theorem FullSidedWait.interior_positive {m : ℕ} (h : FullSidedWait c m)
    (hi : k.IsInterior) : 1 ≤ c k := by
  by_contra hn
  have hnonneg : 0 ≤ c k := h.nonneg k
  have hk : c k = 0 := by omega
  obtain ⟨rfl, hv⟩ := rank_eq_one_of_interior_and_missing h hk hi
  have he : k = (1 : Rank 1) := Fin.ext hv
  subst k
  obtain ⟨u, hu⟩ := h.draw 0
  obtain ⟨v, hv⟩ := h.draw 2
  obtain ⟨hl, _, _, _⟩ :=
    waits_across_missing_rank hk (by decide : (0 : Rank 1) < 1) (by decide : (1 : Rank 1) < 2) hu hv
  have hzero : c 0 % 3 = 2 := by
    have hL : (c.leftOf (1 : Rank 1)).size = c 0 := by
      change (∑ i : Fin 3, if i < 1 then c i else 0) = c 0
      rw [Fin.sum_univ_three]
      have h₀ : (0 : Fin 3) < 1 := by decide
      have h₂ : ¬(2 : Fin 3) < 1 := by decide
      simp [h₀, h₂]
    rwa [hL] at hl
  have hs : c.rankSum % 3 = 2 := by
    change (∑ i : Fin 3, (Rank.number (n := 1) i : ℤ) * c i) % 3 = 2
    rw [Fin.sum_univ_three]
    simp [Rank.number, hk]
    omega
  obtain ⟨j, hj⟩ := h.draw 1
  have hs' : c.fixedClass = (1 : Rank 1).residue := Fin.ext (by
    simp [Hand.fixedClass, Rank.residue, Rank.number, hs])
  have hj' : j.residue = (1 : Rank 1).residue := by
    rw [hj.residue_eq, (c.partnerClass_eq_self_iff _).2 hs'.symm]
  have hje : j = (1 : Rank 1) := by
    apply Fin.ext
    have hi' : (j.val + 1) % 3 = 2 := congrArg Fin.val hj'
    have := j.isLt
    omega
  subst j
  have hb := Meldable.nonneg hj (1 : Rank 1)
  simp [hk] at hb

/-- A pair usable by draws on both sides of its rank has at least three tiles there. -/
public theorem incoming_edges_both_sides {a b j : Rank n} (ha : a < j) (hb : j < b)
    (hau : DrawPair c a j) (hbv : DrawPair c b j) : 3 ≤ c j := by
  by_contra hn
  have ht := hau.two_le ha.ne
  have hj : c j = 2 := by omega
  let d := c - Hand.pair j
  have hd : d j = 0 := by simp [d, hj]
  have he₁ : Meldable (d + Hand.tile a) := by
    unfold DrawPair at hau
    convert hau using 1
    funext i
    simp [d]
    ring
  have he₂ : Meldable (d + Hand.tile b) := by
    unfold DrawPair at hbv
    convert hbv using 1
    funext i
    simp [d]
    ring
  have hl₁ := ((meldable_split (c := d + Hand.tile a) (k := j) (by
    simp [hd, ha.ne'])).1 he₁).1.size_mod
  have hl₂ := ((meldable_split (c := d + Hand.tile b) (k := j) (by
    simp [hd, hb.ne])).1 he₂).1.size_mod
  simp [map_add, ha, not_lt_of_gt hb] at hl₁ hl₂
  omega

end Ninegates
