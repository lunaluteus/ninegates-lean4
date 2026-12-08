/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Intervals
public import Ninegates.Reverse
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype

/-!
# The eight classified families

The hands listed in *Beyond Nine Gates* (arXiv:2611.06944) are built from
intervals of single tiles and hand-specific pairs or triplets. Explicit tilings
of intervals give winning decompositions for all three draw classes.
-/

open scoped BigOperators
namespace Ninegates
variable {n : ℕ}

private theorem rankInterval_size {start length : ℕ} (hstart : 0 < start)
    (hend : start + length ≤ 3 * n + 1) : (Hand.rankInterval n start length).size = length := by
  unfold Hand.size Hand.rankInterval
  rw [show (∑ i : Rank n, if start ≤ i.number ∧ i.number < start + length then (1 : ℤ) else 0) =
      ∑ i : Rank n, (fun k : ℕ => if start ≤ k + 1 ∧ k + 1 < start + length
        then (1 : ℤ) else 0) i.val by rfl]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if start ≤ k + 1 ∧ k + 1 < start + length
    then (1 : ℤ) else 0), ← Finset.sum_filter]
  have h : (Finset.range (3 * n)).filter (fun k => start ≤ k + 1 ∧ k + 1 < start + length) =
      Finset.Ico (start - 1) (start + length - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h]
  simp [show start + length - 1 - (start - 1) = length by omega]

private theorem meldable_rankInterval {start length : ℕ} (hstart : 0 < start)
    (hend : start + length ≤ 3 * n + 1) (hdiv : 3 ∣ length) :
    Meldable (Hand.rankInterval n start length) :=
  (sequentiallyMeldable_rankInterval hstart hend hdiv).meldable

private theorem tile_eq_iff_number {i j : Rank n} :
    i = j ↔ i.number = j.number := Rank.number_injective.eq_iff.symm

private theorem rankInterval_split_sub_tile {i : Rank n} {a b : ℕ}
    (ha : a ≤ i.number) (hb : i.number < b) :
    Hand.rankInterval n a (b - a) - Hand.tile i =
      Hand.rankInterval n a (i.number - a) +
        Hand.rankInterval n (i.number + 1) (b - (i.number + 1)) := by
  funext j
  simp only [Pi.sub_apply, Pi.add_apply, Hand.rankInterval_apply, Hand.tile_apply,
    tile_eq_iff_number]
  split_ifs <;> omega

private theorem rankInterval_sub_tile_meldable {i : Rank n} {a b : ℕ} (ha₀ : 0 < a)
    (ha : a ≤ i.number) (hb : i.number < b) (hb₁ : b ≤ 3 * n + 1)
    (hl : 3 ∣ i.number - a) (hr : 3 ∣ b - (i.number + 1)) :
    Meldable (Hand.rankInterval n a (b - a) - Hand.tile i) := by
  rw [rankInterval_split_sub_tile ha hb]
  exact (meldable_rankInterval ha₀ (by omega) hl).add
    (meldable_rankInterval (by omega) (by omega) hr)

private theorem SequentiallyMeldable.add {a b : Hand n} (ha : SequentiallyMeldable a)
    (hb : SequentiallyMeldable b) : SequentiallyMeldable (a + b) := by
  obtain ⟨σ, hσ, rfl⟩ := ha
  obtain ⟨τ, hτ, rfl⟩ := hb
  exact ⟨σ + τ, fun i => add_nonneg (hσ i) (hτ i), sequenceHand_add σ τ⟩

/-- Add one tile in class 1 and one in class 0 to the interior interval.
When the added tiles are ordered, the result splits into three tiled intervals.
Neighboring tiles in the opposite order give two overlapping sequences. -/
public theorem sequentiallyMeldable_interior_add_tiles {p q : Rank n}
    (hp : p.number % 3 = 1) (hq : q.number % 3 = 0)
    (hn : 2 ≤ n) (horder : p.number ≤ q.number + 1) :
    SequentiallyMeldable (Hand.rankInterval n 2 (3 * n - 2) + Hand.tile p + Hand.tile q) := by
  have hpmin := p.number_pos
  have hqmin := q.number_pos
  have hpmax := p.number_le
  have hqmax := q.number_le
  by_cases hle : p.number ≤ q.number
  · let a := Hand.rankInterval n 2 (p.number - 1)
    let b := Hand.rankInterval n p.number (q.number + 1 - p.number)
    let c := Hand.rankInterval n q.number (3 * n - q.number)
    have h : Hand.rankInterval n 2 (3 * n - 2) + Hand.tile p + Hand.tile q = a + b + c := by
      funext j
      have hj := j.number_pos
      have hj' := j.number_le
      simp only [Pi.add_apply, Hand.rankInterval_apply, Hand.tile_apply,
        tile_eq_iff_number, a, b, c]
      split_ifs <;> omega
    rw [h]
    exact ((sequentiallyMeldable_rankInterval (by decide) (by omega) (by omega)).add
      (sequentiallyMeldable_rankInterval (by omega) (by omega) (by omega))).add
      (sequentiallyMeldable_rankInterval (by omega) (by omega) (by omega))
  · let a := Hand.rankInterval n 2 (q.number - 3)
    let b := Hand.rankInterval n (q.number - 1) 3
    let c := Hand.rankInterval n q.number 3
    let d := Hand.rankInterval n (q.number + 3) (3 * n - q.number - 3)
    have h : Hand.rankInterval n 2 (3 * n - 2) + Hand.tile p + Hand.tile q = a + b + c + d := by
      funext j
      have hj := j.number_pos
      have hj' := j.number_le
      simp only [Pi.add_apply, Hand.rankInterval_apply, Hand.tile_apply,
        tile_eq_iff_number, a, b, c, d]
      split_ifs <;> omega
    rw [h]
    exact (((sequentiallyMeldable_rankInterval (by decide) (by omega) (by omega)).add
      (sequentiallyMeldable_rankInterval (by omega) (by omega) (by omega))).add
      (sequentiallyMeldable_rankInterval (by omega) (by omega) (by omega))).add
      (sequentiallyMeldable_rankInterval (by omega) (by omega) (by omega))

/-- An interior interval with two extra triplets, one from each interchanging class when the
fixed class is 2. -/
@[expose] public def classifyFamilyTwo (p q : Rank n) : Hand n :=
  Hand.rankInterval n 2 (3 * n - 2) + Hand.triplet p + Hand.triplet q

/-- A tiled interval starting at rank 3 and one sequence beginning at rank 1 or 2,
with a pair at rank 3 and another at rank `3 * n - 1`. -/
@[expose] public def classifyFamilyOne (n : ℕ) (hn : 2 ≤ n) (b : Bool) : Hand n :=
  Hand.rankInterval n 3 (3 * n - 3) + Hand.rankInterval n (if b then 2 else 1) 3 +
    Hand.pair ⟨2, by omega⟩ + Hand.pair ⟨3 * n - 2, by omega⟩

/-- The eight full-sided wait families in the classification for order at least two. -/
public inductive Family where
  | a
  | b
  | bRev
  | c
  | cRev
  | d
  | dRev
  | e
  deriving DecidableEq, Fintype

/-- The multiplicity vector for the selected family at order `n`. -/
@[expose] public def familyHand (n : ℕ) (hn : 2 ≤ n) : Family → Hand n
  | .a => classifyFamilyTwo ⟨0, by omega⟩ ⟨3 * n - 1, by omega⟩
  | .b => classifyFamilyTwo ⟨0, by omega⟩ ⟨3 * n - 4, by omega⟩
  | .bRev => classifyFamilyTwo ⟨3, by omega⟩ ⟨3 * n - 1, by omega⟩
  | .c => classifyFamilyOne n hn false
  | .cRev => (classifyFamilyOne n hn false).reverse
  | .d => classifyFamilyOne n hn true
  | .dRev => (classifyFamilyOne n hn true).reverse
  | .e => classifyFamilyTwo ⟨3, by omega⟩ ⟨3 * n - 4, by omega⟩

/-- Reversal exchanges each marked family with its unmarked partner and fixes A and E. -/
@[expose] public def Family.reverse : Family → Family
  | .a => .a
  | .b => .bRev
  | .bRev => .b
  | .c => .cRev
  | .cRev => .c
  | .d => .dRev
  | .dRev => .d
  | .e => .e

/-- Reversal of the rank order acts on the family labels. -/
@[simp] public theorem familyHand_reverse (hn : 2 ≤ n) (f : Family) :
    (familyHand n hn f).reverse = familyHand n hn f.reverse := by
  cases f <;> simp only [Family.reverse, familyHand, Hand.reverse_reverse]
  all_goals
    funext i
    simp only [classifyFamilyTwo, Hand.reverse, Pi.add_apply, Hand.rankInterval_apply,
      Hand.triplet_apply, Fin.ext_iff, Rank.number, Fin.val_rev]
    split_ifs <;> omega

/-- The two extra triplets of family E are adjacent at order two. -/
public theorem familyHand_e_order_two :
    familyHand 2 (by decide) .e = ![0, 1, 4, 4, 1, 0] := by
  funext i
  fin_cases i <;> decide

/-- The two possible ranks in each interchanging class give families A, B, B' and E. -/
public theorem exists_familyHand_eq_classifyFamilyTwo (hn : 2 ≤ n) {p q : Rank n}
    (hp : p.number = 1 ∨ p.number = 4) (hq : q.number = 3 * n - 3 ∨ q.number = 3 * n) :
    ∃ f : Family, familyHand n hn f = classifyFamilyTwo p q := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · refine ⟨.b, ?_⟩
    have ep : p = ⟨0, by omega⟩ := Rank.number_injective (by simpa [Rank.number] using hp)
    have eq : q = ⟨3 * n - 4, by omega⟩ := Rank.number_injective (by simp [Rank.number] at *; omega)
    simp [familyHand, ep, eq]
  · refine ⟨.a, ?_⟩
    have ep : p = ⟨0, by omega⟩ := Rank.number_injective (by simpa [Rank.number] using hp)
    have eq : q = ⟨3 * n - 1, by omega⟩ := Rank.number_injective (by simp [Rank.number] at *; omega)
    simp [familyHand, ep, eq]
  · refine ⟨.e, ?_⟩
    have ep : p = ⟨3, by omega⟩ := Rank.number_injective (by simpa [Rank.number] using hp)
    have eq : q = ⟨3 * n - 4, by omega⟩ := Rank.number_injective (by simp [Rank.number] at *; omega)
    simp [familyHand, ep, eq]
  · refine ⟨.bRev, ?_⟩
    have ep : p = ⟨3, by omega⟩ := Rank.number_injective (by simpa [Rank.number] using hp)
    have eq : q = ⟨3 * n - 1, by omega⟩ := Rank.number_injective (by simp [Rank.number] at *; omega)
    simp [familyHand, ep, eq]

/-- The choice of the initial sequence gives families C and D. -/
public theorem exists_familyHand_eq_classifyFamilyOne (hn : 2 ≤ n) (b : Bool) :
    ∃ f : Family, familyHand n hn f = classifyFamilyOne n hn b := by
  cases b
  · exact ⟨.c, rfl⟩
  · exact ⟨.d, rfl⟩

private theorem drawPair_of_sub_tile {h : Hand n} {i p q : Rank n}
    (hm : Meldable (h - Hand.tile i)) :
    DrawPair (h + Hand.triplet p + Hand.triplet q) i i := by
  have he : h + Hand.triplet p + Hand.triplet q + Hand.tile i - Hand.pair i =
      (h - Hand.tile i) + Hand.triplet p + Hand.triplet q := by
    simp only [Hand.pair, two_nsmul]
    abel
  rw [DrawPair, he]
  exact (hm.add (Meldable.triplet p)).add (Meldable.triplet q)

/-- The four families with fixed class 2 are full-sided. -/
public theorem fullSidedWait_classifyFamilyTwo (hn : 2 ≤ n) {p q : Rank n}
    (hp : p.number = 1 ∨ p.number = 4) (hq : q.number = 3 * n - 3 ∨ q.number = 3 * n) :
    FullSidedWait (classifyFamilyTwo p q) (n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [classifyFamilyTwo, Pi.zero_apply, Pi.add_apply, Hand.rankInterval_apply,
      Hand.triplet_apply]
    split_ifs <;> omega
  · simp only [classifyFamilyTwo, Hand.size_add, Hand.size_triplet,
      rankInterval_size (by decide : 0 < 2) (by omega : 2 + (3 * n - 2) ≤ 3 * n + 1)]
    omega
  · intro i
    have hi₀ := i.number_pos
    have hi₁ := i.number_le
    have hp₁ : p.number % 3 = 1 := by omega
    have hq₀ : q.number % 3 = 0 := by omega
    by_cases hi : i.number % 3 = 2
    · refine ⟨i, drawPair_of_sub_tile ?_⟩
      exact rankInterval_sub_tile_meldable (by decide) (by omega) (by omega : i.number < 3 * n)
        (by omega) (by omega) (by omega)
    by_cases hi' : i.number % 3 = 1
    · refine ⟨q, ?_⟩
      have h := sequentiallyMeldable_interior_add_tiles hi' hq₀ hn (by omega)
      have he : classifyFamilyTwo p q + Hand.tile i - Hand.pair q =
          (Hand.rankInterval n 2 (3 * n - 2) + Hand.tile i + Hand.tile q) +
            Hand.triplet p := by
        simp only [classifyFamilyTwo, Hand.pair, Hand.triplet, two_nsmul, three_nsmul]
        abel
      rw [DrawPair, he]
      exact h.meldable.add (Meldable.triplet p)
    · refine ⟨p, ?_⟩
      have h := sequentiallyMeldable_interior_add_tiles hp₁ (by omega : i.number % 3 = 0)
        hn (by omega)
      have he : classifyFamilyTwo p q + Hand.tile i - Hand.pair p =
          (Hand.rankInterval n 2 (3 * n - 2) + Hand.tile p + Hand.tile i) +
            Hand.triplet q := by
        simp only [classifyFamilyTwo, Hand.pair, Hand.triplet, two_nsmul, three_nsmul]
        abel
      rw [DrawPair, he]
      exact h.meldable.add (Meldable.triplet q)

private theorem classOne_interval_move_left_end (hn : 2 ≤ n) {i p : Rank n}
    (hp : p.number = 3) (hi : i.number % 3 = 0) :
    Meldable (Hand.rankInterval n 3 (3 * n - 3) - Hand.tile p + Hand.tile i) := by
  have hi₀ := i.number_pos
  have hi₁ := i.number_le
  have he : Hand.rankInterval n 3 (3 * n - 3) - Hand.tile p + Hand.tile i =
      Hand.rankInterval n 4 (i.number - 3) + Hand.rankInterval n i.number (3 * n - i.number) := by
    funext j
    simp only [Pi.sub_apply, Pi.add_apply, Hand.rankInterval_apply, Hand.tile_apply,
      tile_eq_iff_number, hp]
    split_ifs <;> omega
  rw [he]
  exact (meldable_rankInterval (by decide) (by omega) (by omega)).add
    (meldable_rankInterval hi₀ (by omega) (by omega))

private theorem classOne_interval_move_right_end (hn : 2 ≤ n) {i q : Rank n}
    (hq : q.number = 3 * n - 1) (hi : i.number % 3 = 2) :
    Meldable (Hand.rankInterval n 3 (3 * n - 3) - Hand.tile q + Hand.tile i) := by
  have hi₀ := i.number_pos
  have hi₁ := i.number_le
  have he : Hand.rankInterval n 3 (3 * n - 3) - Hand.tile q + Hand.tile i =
      Hand.rankInterval n 3 (i.number - 2) +
        Hand.rankInterval n i.number (3 * n - 1 - i.number) := by
    funext j
    simp only [Pi.sub_apply, Pi.add_apply, Hand.rankInterval_apply, Hand.tile_apply,
      tile_eq_iff_number, hq]
    split_ifs <;> omega
  rw [he]
  exact (meldable_rankInterval (by decide) (by omega) (by omega)).add
    (meldable_rankInterval hi₀ (by omega) (by omega))

private theorem classifyFamilyOne_eq_false (hn : 2 ≤ n) :
    classifyFamilyOne n hn false =
      Hand.rankInterval n 1 (3 * n - 2) +
        Hand.triplet ⟨2, by omega⟩ + Hand.triplet ⟨3 * n - 2, by omega⟩ := by
  funext i
  simp only [classifyFamilyOne, Bool.false_eq_true, ite_false, Pi.add_apply,
    Hand.rankInterval_apply, Hand.pair_apply, Hand.triplet_apply, tile_eq_iff_number, Rank.number]
  split_ifs <;> omega

private theorem classifyFamilyOne_eq_true (hn : 2 ≤ n) :
    classifyFamilyOne n hn true =
      (Hand.rankInterval n 2 3 + Hand.rankInterval n 4 (3 * n - 5)) +
        Hand.triplet ⟨2, by omega⟩ + Hand.triplet ⟨3 * n - 2, by omega⟩ := by
  funext i
  simp only [classifyFamilyOne, ite_true, Pi.add_apply, Hand.rankInterval_apply,
    Hand.pair_apply, Hand.triplet_apply, tile_eq_iff_number, Rank.number]
  split_ifs <;> omega

private theorem classOne_fixed_draw (hn : 2 ≤ n) (b : Bool) {i : Rank n}
    (hi : i.number % 3 = 1) : ∃ j, DrawPair (classifyFamilyOne n hn b) i j := by
  have hi₀ := i.number_pos
  have hi₁ := i.number_le
  cases b
  · rw [classifyFamilyOne_eq_false hn]
    refine ⟨i, drawPair_of_sub_tile ?_⟩
    exact rankInterval_sub_tile_meldable (a := 1) (b := 3 * n - 1) (by decide) (by omega)
      (by omega : i.number < 3 * n - 1) (by omega) (by omega) (by omega)
  · rw [classifyFamilyOne_eq_true hn]
    let p : Rank n := ⟨2, by omega⟩
    let q : Rank n := ⟨3 * n - 2, by omega⟩
    let j : Rank n := ⟨3, by omega⟩
    have hj : j.number = 4 := rfl
    let h := Hand.rankInterval n 2 3 + Hand.rankInterval n 4 (3 * n - 5)
    by_cases hi' : i.number = 1
    · refine ⟨j, ?_⟩
      have he : h + Hand.triplet p + Hand.triplet q + Hand.tile i - Hand.pair j =
          Hand.rankInterval n 1 3 + Hand.rankInterval n 5 (3 * n - 6) +
            Hand.triplet p + Hand.triplet q := by
        funext k
        simp only [h, Pi.add_apply, Pi.sub_apply, Hand.rankInterval_apply, Hand.pair_apply,
          Hand.tile_apply, tile_eq_iff_number, hi', hj]
        split_ifs <;> omega
      rw [DrawPair, he]
      exact (((meldable_rankInterval (by decide) (by omega) (by decide)).add
        (meldable_rankInterval (by decide) (by omega) (by omega))).add
        (Meldable.triplet p)).add (Meldable.triplet q)
    · refine ⟨i, drawPair_of_sub_tile ?_⟩
      have he : h - Hand.tile i = Hand.rankInterval n 2 3 +
          (Hand.rankInterval n 4 (3 * n - 5) - Hand.tile i) := by
        dsimp [h]
        abel
      rw [he]
      exact (meldable_rankInterval (by decide) (by omega) (by decide)).add
        (rankInterval_sub_tile_meldable (a := 4) (b := 3 * n - 1) (by decide) (by omega)
          (by omega : i.number < 3 * n - 1) (by omega) (by omega) (by omega))

/-- The two families with fixed class 1 are full-sided. -/
public theorem fullSidedWait_classifyFamilyOne (hn : 2 ≤ n) (b : Bool) :
    FullSidedWait (classifyFamilyOne n hn b) (n + 1) := by
  let p : Rank n := ⟨2, by omega⟩
  let q : Rank n := ⟨3 * n - 2, by omega⟩
  let start := if b then 2 else 1
  have hp : p.number = 3 := rfl
  have hq : q.number = 3 * n - 1 := by simp [q, Rank.number]; omega
  have hstart : start = 1 ∨ start = 2 := by cases b <;> decide
  have hs : Meldable (Hand.rankInterval n start 3) :=
    meldable_rankInterval (by omega) (by omega) (by decide)
  have hsSize : (Hand.rankInterval n (if b then 2 else 1) 3).size = 3 :=
    rankInterval_size (by change 0 < start; omega) (by change start + 3 ≤ 3 * n + 1; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [classifyFamilyOne, Pi.zero_apply, Pi.add_apply, Hand.rankInterval_apply,
      Hand.pair_apply]
    split_ifs <;> omega
  · simp only [classifyFamilyOne, Hand.size_add, Hand.size_pair, hsSize,
      rankInterval_size (by decide : 0 < 3) (by omega : 3 + (3 * n - 3) ≤ 3 * n + 1)]
    omega
  · intro i
    by_cases hi : i.number % 3 = 1
    · exact classOne_fixed_draw hn b hi
    by_cases hi' : i.number % 3 = 0
    · refine ⟨q, ?_⟩
      have he : classifyFamilyOne n hn b + Hand.tile i - Hand.pair q =
          (Hand.rankInterval n 3 (3 * n - 3) - Hand.tile p + Hand.tile i) +
            Hand.rankInterval n start 3 + Hand.triplet p := by
        simp only [classifyFamilyOne, Hand.pair, Hand.triplet, two_nsmul, three_nsmul]
        change _ + Hand.rankInterval n start 3 + _ + _ + _ - _ = _
        abel
      rw [DrawPair, he]
      exact ((classOne_interval_move_left_end hn hp hi').add hs).add (Meldable.triplet p)
    · refine ⟨p, ?_⟩
      have he : classifyFamilyOne n hn b + Hand.tile i - Hand.pair p =
          (Hand.rankInterval n 3 (3 * n - 3) - Hand.tile q + Hand.tile i) +
            Hand.rankInterval n start 3 + Hand.triplet q := by
        simp only [classifyFamilyOne, Hand.pair, Hand.triplet, two_nsmul, three_nsmul]
        change _ + Hand.rankInterval n start 3 + _ + _ + _ - _ = _
        abel
      rw [DrawPair, he]
      exact ((classOne_interval_move_right_end hn hq (by omega)).add hs).add (Meldable.triplet q)

/-- Each of the eight families gives a full-sided `(n,n+1)`-wait. -/
public theorem fullSidedWait_familyHand (hn : 2 ≤ n) (f : Family) :
    FullSidedWait (familyHand n hn f) (n + 1) := by
  cases f
  case a =>
    exact fullSidedWait_classifyFamilyTwo hn (Or.inl rfl)
      (Or.inr (by simp [Rank.number]; omega))
  case b =>
    exact fullSidedWait_classifyFamilyTwo hn (Or.inl rfl)
      (Or.inl (by simp [Rank.number]; omega))
  case bRev =>
    exact fullSidedWait_classifyFamilyTwo hn (Or.inr rfl)
      (Or.inr (by simp [Rank.number]; omega))
  case c => exact fullSidedWait_classifyFamilyOne hn false
  case cRev => exact (fullSidedWait_classifyFamilyOne hn false).reverse
  case d => exact fullSidedWait_classifyFamilyOne hn true
  case dRev => exact (fullSidedWait_classifyFamilyOne hn true).reverse
  case e =>
    exact fullSidedWait_classifyFamilyTwo hn (Or.inr rfl)
      (Or.inl (by simp [Rank.number]; omega))

private def boundarySignature : Family → ℤ × ℤ × ℤ × ℤ
  | .a => (3, 3, 1, 1)
  | .b => (3, 0, 1, 1)
  | .bRev => (0, 3, 1, 1)
  | .c => (1, 0, 1, 3)
  | .cRev => (0, 1, 3, 1)
  | .d => (0, 0, 1, 3)
  | .dRev => (0, 0, 3, 1)
  | .e => (0, 0, 1, 1)

private theorem boundarySignature_familyHand (hn : 2 ≤ n) (f : Family) :
    (familyHand n hn f ⟨0, by omega⟩, familyHand n hn f ⟨3 * n - 1, by omega⟩,
      familyHand n hn f ⟨1, by omega⟩, familyHand n hn f ⟨3 * n - 2, by omega⟩) =
      boundarySignature f := by
  cases f <;>
    simp only [boundarySignature, familyHand, classifyFamilyTwo,
      classifyFamilyOne, Hand.reverse, Pi.add_apply, Hand.rankInterval_apply, Hand.triplet_apply,
      Hand.pair_apply, Fin.ext_iff, Rank.number, Fin.val_rev, Bool.false_eq_true, ite_false,
      ite_true, Prod.mk.injEq]
  all_goals
    repeat' apply And.intro
  all_goals
    simp (disch := omega) [ite_eq_left, ite_eq_right]

/-- The multiplicities at the first two and last two ranks distinguish the eight families. -/
public theorem familyHand_injective (hn : 2 ≤ n) : Function.Injective (familyHand n hn) := by
  intro f g h
  have he := congrArg (fun c : Hand n => (c ⟨0, by omega⟩, c ⟨3 * n - 1, by omega⟩,
    c ⟨1, by omega⟩, c ⟨3 * n - 2, by omega⟩)) h
  rw [boundarySignature_familyHand hn f, boundarySignature_familyHand hn g] at he
  cases f <;> cases g <;> simp [boundarySignature] at he ⊢

/-- There are eight family labels. -/
public theorem card_family : Fintype.card Family = 8 := by decide

private theorem classifyFamilyTwo_le_three_iff (hn : 2 ≤ n) {p q : Rank n}
    (hp : p.number = 1 ∨ p.number = 4) (hq : q.number = 3 * n - 3 ∨ q.number = 3 * n) :
    (∀ i, classifyFamilyTwo p q i ≤ 3) ↔ p.number = 1 ∧ q.number = 3 * n := by
  constructor
  · intro h
    have hₚ := h p
    have hq' := h q
    simp only [classifyFamilyTwo, Pi.add_apply, Hand.rankInterval_apply, Hand.triplet_apply,
      ite_true] at hₚ hq'
    constructor
    · split_ifs at hₚ <;> omega
    · split_ifs at hq' <;> omega
  · rintro ⟨hp', hq'⟩ i
    simp only [classifyFamilyTwo, Pi.add_apply, Hand.rankInterval_apply, Hand.triplet_apply,
      tile_eq_iff_number, hp', hq']
    split_ifs <;> omega

private theorem four_le_classifyFamilyOne_rank_three (hn : 2 ≤ n) (b : Bool) :
    4 ≤ classifyFamilyOne n hn b ⟨2, by omega⟩ := by
  cases b <;>
    simp only [classifyFamilyOne, Pi.add_apply, Hand.rankInterval_apply,
      Hand.pair_apply, Fin.ext_iff, Rank.number, Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> omega

private theorem classifyFamilyOne_not_all_le_three (hn : 2 ≤ n) (b : Bool) :
    ¬ ∀ i, classifyFamilyOne n hn b i ≤ 3 := by
  intro h
  have hi := h ⟨2, by omega⟩
  have he := four_le_classifyFamilyOne_rank_three hn b
  omega

private theorem classifyFamilyOne_reverse_not_all_le_three (hn : 2 ≤ n) (b : Bool) :
    ¬ ∀ i, (classifyFamilyOne n hn b).reverse i ≤ 3 := by
  intro h
  apply classifyFamilyOne_not_all_le_three hn b
  intro i
  simpa only [Hand.reverse, Fin.rev_rev] using h i.rev

/-- Family A is the unique live family for orders at least two. -/
public theorem liveFullSidedWait_familyHand_iff (hn : 2 ≤ n) (f : Family) :
    LiveFullSidedWait (familyHand n hn f) (n + 1) ↔ f = Family.a := by
  rw [liveFullSidedWait_iff]
  simp only [fullSidedWait_familyHand hn f, true_and]
  cases f
  case a =>
    rw [familyHand, classifyFamilyTwo_le_three_iff hn (Or.inl rfl)
      (Or.inr (by simp [Rank.number]; omega))]
    simp [Rank.number]
    omega
  case b =>
    rw [familyHand, classifyFamilyTwo_le_three_iff hn (Or.inl rfl)
      (Or.inl (by simp [Rank.number]; omega))]
    simp [Rank.number]
    omega
  case bRev =>
    rw [familyHand, classifyFamilyTwo_le_three_iff hn (Or.inr rfl)
      (Or.inr (by simp [Rank.number]; omega))]
    simp [Rank.number]
  case c => simpa only [familyHand, reduceCtorEq, iff_false] using
    classifyFamilyOne_not_all_le_three hn false
  case cRev => simpa only [familyHand, reduceCtorEq, iff_false] using
    classifyFamilyOne_reverse_not_all_le_three hn false
  case d => simpa only [familyHand, reduceCtorEq, iff_false] using
    classifyFamilyOne_not_all_le_three hn true
  case dRev => simpa only [familyHand, reduceCtorEq, iff_false] using
    classifyFamilyOne_reverse_not_all_le_three hn true
  case e =>
    rw [familyHand, classifyFamilyTwo_le_three_iff hn (Or.inr rfl)
      (Or.inl (by simp [Rank.number]; omega))]
    simp [Rank.number]

/-- All classified hands satisfy the four-copy bound before the draw. -/
public theorem familyHand_le_four (hn : 2 ≤ n) (f : Family) (i : Rank n) :
    familyHand n hn f i ≤ 4 := by
  cases f <;>
    simp only [familyHand, classifyFamilyTwo, classifyFamilyOne, Hand.reverse, Pi.add_apply,
      Hand.rankInterval_apply, Hand.triplet_apply, Hand.pair_apply, Fin.ext_iff, Rank.number,
      Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> omega

end Ninegates
