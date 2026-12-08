/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.TileMove
public import Ninegates.Reverse
import Mathlib.Tactic.Abel

/-!
# Tile movement in canonical meld placements

A move changes the sequence coefficients by a signed list of shifted sequences.
Canonicalizing these coefficients accounts for the triplets gained or lost.
The four cases below follow the tile-moving table in *Beyond Nine Gates*
(arXiv:2611.06944).
-/

namespace Ninegates

variable {n : ℕ}

namespace MeldPlacement

/-- A canonical placement for moving a tile to the right within its residue class. -/
@[expose] public def moveRight (p : MeldPlacement n) (i j : Rank n) : MeldPlacement n :=
  { p with seq := p.seq + moveSequences i j }.normalize

/-- Normalizing the sequence change produces a canonical placement. -/
public theorem moveRight_canonical (p : MeldPlacement n) (i j : Rank n) :
    (p.moveRight i j).Canonical :=
  normalize_canonical _

/-- The updated placement represents the hand after moving the tile. -/
public theorem hand_moveRight (p : MeldPlacement n) {i j : Rank n}
    (hij : i ≤ j) (hm : i.residue = j.residue) :
    (p.moveRight i j).hand = move p.hand i j := by
  rw [moveRight, hand_normalize]
  funext k
  simp only [hand, move, Pi.add_apply, Pi.sub_apply, sequenceHand_add,
    sequenceHand_moveSequences hij hm]
  omega

/-- At the start of a rightward move, subtract one sequence at the source and add one at the
next rank, reducing both coefficients modulo three. This describes the entire sequence change
for a move of exactly three ranks. -/
public theorem moveRight_seq_begin (p : MeldPlacement n) {i j : Rank n} (k : SeqStart n)
    (hij : i.number < j.number) (hm : i.residue = j.residue)
    (hk : k.val + 1 ≤ i.number + 2 ∨ j.number = i.number + 3) :
    (p.moveRight i j).seq k = (p.seq k +
      ((if k.val + 1 = i.number + 1 then 1 else 0) -
        (if k.val + 1 = i.number then 1 else 0))) % 3 := by
  have hchange := seqAt_moveSequences_begin hij hm hk
  rw [seqAt_start] at hchange
  simp only [moveRight, normalize_seq, Pi.add_apply, hchange]

/-- For a canonical placement, nonnegative triplet coefficients suffice for meldability. -/
public theorem Canonical.meldable_iff {p : MeldPlacement n} (hp : p.Canonical) :
    Meldable p.hand ↔ 0 ≤ p.trip := by
  constructor
  · intro h
    have ht := ((meldable_iff_scan _).mp h).2
    rw [hp.eq_scanPlacement]
    exact ht
  · exact fun ht => ⟨p, ⟨fun i => (hp i).1, ht⟩, rfl⟩

end MeldPlacement

/-- The four cases in which a canonical meld placement permits a move from
rank `r` to rank `r + 3`. -/
@[expose] public def CanMoveThreeRight (p : MeldPlacement n) (r : ℕ) : Prop :=
  let a := seqAt p.seq r
  let b := seqAt p.seq (r + 1)
  (1 ≤ a ∧ b ≤ 1) ∨ (1 ≤ a ∧ b = 2) ∨
  (a = 0 ∧ b ≤ 1 ∧ ∀ k : Rank n, r ≤ k.number → k.number < r + 3 → 1 ≤ p.trip k) ∨
  (a = 0 ∧ b = 2 ∧ ∀ k : Rank n, k.number = r → 1 ≤ p.trip k)

private theorem moveRight_quotient {p : MeldPlacement n} (hp : p.Canonical)
    {i j : Rank n} (hij : i.number < j.number) (hm : i.residue = j.residue) {k : ℕ}
    (hk : k ≤ i.number + 2 ∨ j.number = i.number + 3) :
    seqAt (p.seq + moveSequences i j) k / 3 =
      (if k = i.number + 1 ∧ seqAt p.seq (i.number + 1) = 2 then 1 else 0) -
      (if k = i.number ∧ seqAt p.seq i.number = 0 then 1 else 0) := by
  have h := hp.seqAt_bounds k
  rw [seqAt_add, seqAt_moveSequences_begin hij hm hk]
  by_cases h₁ : k = i.number + 1
  · subst k
    have hi : i.number + 1 ≠ i.number := by omega
    simp only [hi, ite_true, ite_false, true_and, false_and, sub_zero]
    split <;> omega
  · by_cases h₂ : k = i.number
    · subst k
      simp only [h₁, ite_true, ite_false, true_and, false_and, zero_sub]
      split <;> omega
    · simp only [h₁, h₂, ite_false, false_and, sub_zero]
      omega

private theorem sum_rank_indicators {a : ℕ} (ha : 0 < a) (k : ℕ) (b : Prop)
    [Decidable b] :
    (if k = a ∧ b then (1 : ℤ) else 0) +
      (if k - 1 = a ∧ b then 1 else 0) + (if k - 2 = a ∧ b then 1 else 0) =
        (if a ≤ k ∧ k < a + 3 ∧ b then 1 else 0) := by
  by_cases hb : b
  · simp only [hb, and_true]
    split <;> split <;> split <;> split <;> omega
  · simp [hb]

/-- Triplets near the source change when the sequence coefficients cross a multiple of three.
This formula determines every triplet coefficient for a move of exactly three ranks. -/
public theorem moveRight_trip_begin {p : MeldPlacement n} (hp : p.Canonical)
    {i j k : Rank n} (hij : i.number < j.number) (hm : i.residue = j.residue)
    (hk : k.number ≤ i.number + 2 ∨ j.number = i.number + 3) :
    (p.moveRight i j).trip k = p.trip k +
      (if i.number + 1 ≤ k.number ∧ k.number < i.number + 4 ∧
        seqAt p.seq (i.number + 1) = 2 then 1 else 0) -
      (if i.number ≤ k.number ∧ k.number < i.number + 3 ∧
        seqAt p.seq i.number = 0 then 1 else 0) := by
  have hi := i.number_pos
  rw [MeldPlacement.moveRight, MeldPlacement.normalize_trip]
  dsimp only
  rw [moveRight_quotient hp hij hm hk,
    moveRight_quotient hp hij hm (by omega), moveRight_quotient hp hij hm (by omega)]
  rw [← sum_rank_indicators (by omega : 0 < i.number + 1),
    ← sum_rank_indicators hi]
  omega

/-- A successful move to the right forces the applicable row of the three-rank
move table at the starting rank, even if its destination is farther away. -/
public theorem canMoveThreeRight_of_move {p : MeldPlacement n} (hp : p.Canonical)
    {i j : Rank n} (hij : i.number < j.number) (hm : i.residue = j.residue)
    (h : Meldable (move p.hand i j)) : CanMoveThreeRight p i.number := by
  have he := p.hand_moveRight (i := i) (j := j) (by
    simp only [Rank.number] at hij
    exact Fin.le_iff_val_le_val.mpr (by omega)) hm
  have hnp := (p.moveRight_canonical i j).meldable_iff.mp (he.symm ▸ h)
  have ha := hp.seqAt_bounds i.number
  have hb := hp.seqAt_bounds (i.number + 1)
  by_cases ha' : 1 ≤ seqAt p.seq i.number
  · by_cases hb' : seqAt p.seq (i.number + 1) ≤ 1
    · exact Or.inl ⟨ha', hb'⟩
    · exact Or.inr (Or.inl ⟨ha', by omega⟩)
  · have ha₀ : seqAt p.seq i.number = 0 := by omega
    right
    right
    by_cases hb' : seqAt p.seq (i.number + 1) ≤ 1
    · left
      refine ⟨ha₀, hb', fun k hk hkr => ?_⟩
      have ht : 0 ≤ (p.moveRight i j).trip k := hnp k
      have hh := moveRight_trip_begin hp hij hm (k := k) (Or.inl (by omega))
      rw [hh] at ht
      simp only [hk, hkr, ha₀, and_true, ite_true,
        show seqAt p.seq (i.number + 1) ≠ 2 by omega, and_false, ite_false] at ht
      omega
    · right
      refine ⟨ha₀, by omega, fun k hk => ?_⟩
      have ht : 0 ≤ (p.moveRight i j).trip k := hnp k
      have hh := moveRight_trip_begin hp hij hm (k := k) (Or.inl (by omega))
      rw [hh] at ht
      simp only [hk, ha₀, le_refl, true_and, show i.number < i.number + 3 by omega,
        show ¬ i.number + 1 ≤ i.number by omega, false_and, ite_false, ite_true] at ht
      omega

private theorem residue_eq_of_add_three {i j : Rank n} (h : j.number = i.number + 3) :
    i.residue = j.residue := by
  apply Fin.ext
  simp only [Rank.residue, h]
  omega

/-- The four conditions are necessary and sufficient for a three-rank move. -/
public theorem meldable_move_three_right_iff {p : MeldPlacement n} (hp : p.Canonical)
    (hn : p.Nonneg) {i j : Rank n} (hij : j.number = i.number + 3) :
    Meldable (move p.hand i j) ↔ CanMoveThreeRight p i.number := by
  have hm := residue_eq_of_add_three hij
  have hlt : i.number < j.number := by omega
  refine ⟨canMoveThreeRight_of_move hp hlt hm, fun h => ?_⟩
  have he := p.hand_moveRight (i := i) (j := j) (by
    simp only [Rank.number] at hlt
    exact Fin.le_iff_val_le_val.mpr (by omega)) hm
  rw [← he, (p.moveRight_canonical i j).meldable_iff]
  intro k
  simp only [Pi.zero_apply]
  rw [moveRight_trip_begin hp hlt hm (Or.inr hij)]
  have ht : 0 ≤ p.trip k := hn.2 k
  rcases h with h | h | h | h
  · obtain ⟨ha, hb⟩ := h
    split <;> split <;> omega
  · obtain ⟨ha, hb⟩ := h
    split <;> split <;> omega
  · obtain ⟨ha, hb, hh⟩ := h
    split <;> split
    all_goals first | omega | (have := hh k (by omega) (by omega); omega)
  · obtain ⟨ha, hb, hh⟩ := h
    split <;> split
    all_goals first | omega | (have := hh k (by omega); omega)

/-- A successful three-rank move preserves all canonical triplets if there was no
triplet at its source. -/
public theorem move_three_right_preserves_triplets {p : MeldPlacement n} (hp : p.Canonical)
    {i j : Rank n} (hij : j.number = i.number + 3) (ht : p.trip i = 0)
    (h : Meldable (move p.hand i j)) : p.trip ≤ (p.moveRight i j).trip := by
  have hm := residue_eq_of_add_three hij
  have hlt : i.number < j.number := by omega
  have hcases := canMoveThreeRight_of_move hp hlt hm h
  have ha : 1 ≤ seqAt p.seq i.number := by
    rcases hcases with h₁ | h₂ | h₃ | h₄
    · exact h₁.1
    · exact h₂.1
    · have := h₃.2.2 i le_rfl (by omega)
      omega
    · have := h₄.2.2 i rfl
      omega
  intro k
  change p.trip k ≤ (p.moveRight i j).trip k
  rw [moveRight_trip_begin hp hlt hm (Or.inr hij)]
  have ha' : seqAt p.seq i.number ≠ 0 := by omega
  simp only [ha', and_false, ite_false, sub_zero]
  split <;> omega

/-- The greedy placement of a meldable hand is a nonnegative witness. -/
public theorem Meldable.scanPlacement_spec {c : Hand n} (h : Meldable c) :
    (scanPlacement c).Nonneg ∧ (scanPlacement c).hand = c := by
  have hc := (meldable_iff_scan c).mp h
  exact ⟨⟨fun i => (scanPlacement_canonical c i).1, hc.2⟩, scanPlacement_hand c hc.1⟩

/-- A triplet can be removed from a meldable hand exactly when it occurs in the greedy
placement. -/
public theorem Meldable.sub_triplet_iff {c : Hand n} (h : Meldable c) (i : Rank n) :
    Meldable (c - Hand.triplet i) ↔ 1 ≤ scanTrip c i := by
  let p := scanPlacement c
  obtain ⟨hp, he⟩ := h.scanPlacement_spec
  have hc : (p.subTriplet i).Canonical := scanPlacement_canonical c
  have he' : c - Hand.triplet i = (p.subTriplet i).hand := by
    rw [MeldPlacement.hand_subTriplet, he]
  rw [he', hc.meldable_iff]
  constructor
  · intro ht
    have hi := ht i
    simp only [MeldPlacement.subTriplet, Pi.sub_apply, Hand.tile_apply, ite_true,
      Pi.zero_apply] at hi
    exact le_of_sub_nonneg hi
  · intro hi k
    have ht : 0 ≤ p.trip k := hp.2 k
    simp only [MeldPlacement.subTriplet, Pi.zero_apply, Pi.sub_apply, Hand.tile_apply]
    split
    · rename_i hk
      subst k
      exact sub_nonneg.mpr hi
    · omega

/-- A successful rightward move allows the first three-rank step. -/
public theorem move_three_right_of_move {c : Hand n} {i j k : Rank n}
    (hc : Meldable c) (hij : i.number < j.number) (hm : i.residue = j.residue)
    (hk : k.number = i.number + 3) (h : Meldable (move c i j)) :
    Meldable (move c i k) := by
  obtain ⟨hp, he⟩ := hc.scanPlacement_spec
  rw [← he] at h ⊢
  have hcan := scanPlacement_canonical c
  exact (meldable_move_three_right_iff hcan hp hk).mpr (canMoveThreeRight_of_move hcan hij hm h)

/-- A rightward move to an intermediate rank of the same residue preserves meldability. -/
public theorem meldable_move_intermediate_right {c : Hand n} {i k j : Rank n}
    (hc : Meldable c) (hleft : i.number ≤ k.number) (hright : k.number ≤ j.number)
    (hik : i.residue = k.residue) (hij : i.residue = j.residue)
    (hj : Meldable (move c i j)) : Meldable (move c i k) := by
  generalize hd : k.number - i.number = d
  induction d using Nat.strong_induction_on generalizing c i with
  | ind d ih =>
    by_cases he : i = k
    · subst i
      simpa only [move_self] using hc
    · have hir := i.number_pos
      have hjr := j.number_le
      have hne := Rank.number_injective.ne he
      have hm := congrArg Fin.val hik
      simp only [Rank.residue] at hm
      have hstep : i.number + 3 ≤ k.number := by omega
      let s : Rank n := ⟨i.number + 2, by omega⟩
      have hs : s.number = i.number + 3 := by simp [s, Rank.number, Nat.add_assoc]
      have hsm := residue_eq_of_add_three hs
      have hnext := move_three_right_of_move hc (by omega) hij hs hj
      have hnextj : Meldable (move (move c i s) s j) := by
        rwa [move_move]
      have hi' := ih (k.number - s.number) (by omega) hnext (by omega)
        (hsm.symm.trans hik) (hsm.symm.trans hij) hnextj rfl
      simpa only [move_move] using hi'

/-- The destinations of a tile move that preserve meldability form an interval within
the source rank's residue class. -/
public theorem meldable_move_interval {c : Hand n} {i a b k : Rank n}
    (ha : Meldable (move c i a)) (hb : Meldable (move c i b))
    (hak : a.number ≤ k.number) (hkb : k.number ≤ b.number)
    (ham : a.residue = k.residue) (hbm : a.residue = b.residue) :
    Meldable (move c i k) := by
  have hmov : Meldable (move (move c i a) a b) := by rwa [move_move]
  simpa only [move_move] using meldable_move_intermediate_right ha hak hkb ham hbm hmov

/-- Moving three ranks to the right preserves all other canonical triplets when
the source rank contributed no triplet. -/
public theorem scanTrip_move_three_right_ge {c : Hand n} {i j : Rank n}
    (hc : Meldable c) (hij : j.number = i.number + 3) (ht : scanTrip c i = 0)
    (h : Meldable (move c i j)) : scanTrip c ≤ scanTrip (move c i j) := by
  have he := hc.scanPlacement_spec.2
  have hcan := scanPlacement_canonical c
  have hi := move_three_right_preserves_triplets hcan hij ht
  rw [he] at hi
  have hm := (scanPlacement c).moveRight_canonical i j
  have hhand := (scanPlacement c).hand_moveRight (i := i) (j := j) (by
    simp only [Rank.number] at hij
    exact Fin.le_iff_val_le_val.mpr (by omega)) (residue_eq_of_add_three hij)
  rw [hm.eq_scanPlacement, hhand, he] at hi
  exact hi h

end Ninegates
