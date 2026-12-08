/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Scan
import Mathlib.Tactic.Abel

/-!
# Moving tiles between congruent ranks

A rightward move between congruent ranks shifts a consecutive list of disjoint
sequences one rank to the right. The signed version of this change is available
even when the required sequences are absent. The argument follows the Tile
Moving section of *Beyond Nine Gates* (arXiv:2611.06944).
-/

namespace Ninegates

variable {n : ℕ}

/-- The change in a hand obtained by moving one tile from `i` to `j`. -/
@[expose] public def move (c : Hand n) (i j : Rank n) : Hand n :=
  c - Hand.tile i + Hand.tile j

@[simp] public theorem move_self (c : Hand n) (i : Rank n) : move c i i = c := by
  simp [move]

public theorem move_move (c : Hand n) (i j k : Rank n) :
    move (move c i j) j k = move c i k := by
  simp [move]

@[simp] public theorem reverse_move (c : Hand n) (i j : Rank n) :
    (move c i j).reverse = move c.reverse i.rev j.rev := by
  simp [move]

/-- Whether a sequence starting at `k` is among the sequences shifted by a
rightward move from `i` to `j`. The endpoints are one-based rank numbers. -/
@[expose] public def shiftedStart (i j k : ℕ) : Prop :=
  i ≤ k ∧ k < j ∧ k % 3 = i % 3

public instance (i j k : ℕ) : Decidable (shiftedStart i j k) :=
  inferInstanceAs (Decidable (i ≤ k ∧ k < j ∧ k % 3 = i % 3))

private def shiftedCount (i j k : ℕ) : ℤ :=
  if shiftedStart i j k then 1 else 0

private def moveChange (i j k : ℕ) : ℤ :=
  shiftedCount i j (k - 1) - shiftedCount i j k

/-- Signed sequence coefficients implementing a rightward move. -/
public def moveSequences (i j : Rank n) : SeqStart n → ℤ :=
  fun s => moveChange i.number j.number (s.val + 1)

private theorem seqAt_moveSequences {i j : Rank n} (hm : i.residue = j.residue) (k : ℕ) :
    seqAt (moveSequences i j) k = moveChange i.number j.number k := by
  have hi := i.number_pos
  have hj := j.number_le
  have hmod := congrArg Fin.val hm
  simp only [Rank.residue] at hmod
  cases k with
  | zero =>
    simp [moveChange]
  | succ k =>
    by_cases hk : k < 3 * n - 2
    · simp [seqAt, hk, moveSequences]
    · have hs : ¬ shiftedStart i.number j.number k := by
        unfold shiftedStart
        omega
      have hs' : ¬ shiftedStart i.number j.number (k + 1) := by
        unfold shiftedStart
        omega
      simp [seqAt, hk, moveChange, shiftedCount, hs, hs']

private theorem shiftedCount_sub_three {i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    (hm : i % 3 = j % 3) (k : ℕ) :
    shiftedCount i j (k - 3) - shiftedCount i j k =
      (if k = j then 1 else 0) - (if k = i then 1 else 0) := by
  have hsub : 3 ≤ k → (k - 3) % 3 = k % 3 := by
    intro hk
    have he : k = (k - 3) + 3 := by omega
    conv_rhs => rw [he]
    exact (Nat.add_mod_right _ _).symm
  by_cases h₁ : shiftedStart i j (k - 3) <;> by_cases h₂ : shiftedStart i j k <;>
    simp only [shiftedCount, h₁, h₂, ite_true, ite_false] <;>
    unfold shiftedStart at h₁ h₂ <;>
    split <;> split <;> by_cases hk : 3 ≤ k
  all_goals
    try have := hsub hk
    omega


/-- At the first two starts of a rightward move, one sequence is removed and one is added.
Later starts are unchanged through the next rank, or everywhere for an adjacent move. -/
public theorem seqAt_moveSequences_begin {i j : Rank n} (hij : i.number < j.number)
    (hm : i.residue = j.residue) {k : ℕ} (hk : k ≤ i.number + 2 ∨ j.number = i.number + 3) :
    seqAt (moveSequences i j) k =
      (if k = i.number + 1 then 1 else 0) - (if k = i.number then 1 else 0) := by
  have hi := i.number_pos
  have hmod := congrArg Fin.val hm
  simp only [Rank.residue] at hmod
  rw [seqAt_moveSequences hm]
  have hsub : 1 ≤ k → (k - 1) % 3 = (k + 2) % 3 := by
    intro hk
    have he : k + 2 = (k - 1) + 3 := by omega
    rw [he, Nat.add_mod_right]
  by_cases h₁ : shiftedStart i.number j.number (k - 1) <;>
    by_cases h₂ : shiftedStart i.number j.number k <;>
    simp only [moveChange, shiftedCount, h₁, h₂, ite_true, ite_false] <;>
    unfold shiftedStart at h₁ h₂ <;> rcases hk with hk | hk <;>
    split <;> split <;> by_cases hk₀ : 1 ≤ k
  all_goals
    try have := hsub hk₀
    omega

/-- The signed change telescopes to one tile lost and one tile gained. -/
public theorem sequenceHand_moveSequences {i j : Rank n}
    (hij : i ≤ j) (hm : i.residue = j.residue) :
    sequenceHand (moveSequences i j) = Hand.tile j - Hand.tile i := by
  funext k
  have hi := i.number_pos
  have hnum : i.number ≤ j.number := by
    simpa [Rank.number] using hij
  have hmod := congrArg Fin.val hm
  simp only [Rank.residue] at hmod
  rw [sequenceHand_apply]
  simp only [seqAt_moveSequences hm, moveChange, Pi.sub_apply, Hand.tile_apply]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  have h := shiftedCount_sub_three hi hnum hmod k.number
  have hki : k.number = i.number ↔ k = i := Rank.number_injective.eq_iff
  have hkj : k.number = j.number ↔ k = j := Rank.number_injective.eq_iff
  simp only [hki, hkj] at h
  omega

/-- The rightward move subtracts precisely the starts in the shifted list
and adds the same list shifted one rank to the right. -/
public theorem moveSequences_apply (i j : Rank n) (k : SeqStart n) :
    moveSequences i j k =
      (if shiftedStart i.number j.number k.val then 1 else 0) -
      (if shiftedStart i.number j.number (k.val + 1) then 1 else 0) := by
  rfl

/-- Moving right adds the signed sequence change to the original placement. -/
public theorem move_eq_sequenceHand_add (σ : SeqStart n → ℤ) {i j : Rank n}
    (hij : i ≤ j) (hm : i.residue = j.residue) :
    move (sequenceHand σ) i j = sequenceHand (σ + moveSequences i j) := by
  rw [sequenceHand_add, sequenceHand_moveSequences hij hm, move]
  abel

/-- Moving left subtracts the signed sequence change for the reverse move. -/
public theorem move_eq_sequenceHand_sub (σ : SeqStart n → ℤ) {i j : Rank n}
    (hji : j ≤ i) (hm : i.residue = j.residue) :
    move (sequenceHand σ) i j = sequenceHand (σ - moveSequences j i) := by
  rw [sequenceHand_sub, sequenceHand_moveSequences hji hm.symm, move]
  abel

private theorem sequentiallyMeldable_sequenceHand_iff (σ : SeqStart n → ℤ) :
    SequentiallyMeldable (sequenceHand σ) ↔ 0 ≤ σ := by
  constructor
  · rintro ⟨τ, hτ, he⟩
    rwa [← sequenceHand_injective he]
  · exact fun h => ⟨σ, h, rfl⟩

private theorem move_residue_eq (σ : SeqStart n → ℤ) {i j : Rank n}
    (h : SequentiallyMeldable (move (sequenceHand σ) i j)) : i.residue = j.residue := by
  obtain ⟨τ, _, hτ⟩ := h
  by_contra hne
  have hi := congrArg (fun c : Hand n => c.classSize i.residue) hτ
  have hj := congrArg (fun c : Hand n => c.classSize j.residue) hτ
  simp only [move, Hand.classSize_sub, Hand.classSize_add, Hand.classSize_tile,
    sequenceHand_classSize, hne, Ne.symm hne, ite_false, ite_true] at hi hj
  omega

/-- A move to the right preserves sequential meldability exactly when the ranks are congruent
and every sequence in the shifted list was present. -/
public theorem sequentiallyMeldable_move_right_iff {σ : SeqStart n → ℤ} (hσ : 0 ≤ σ)
    {i j : Rank n} (hij : i ≤ j) :
    SequentiallyMeldable (move (sequenceHand σ) i j) ↔ i.residue = j.residue ∧
      ∀ k : SeqStart n, shiftedStart i.number j.number (k.val + 1) → 1 ≤ σ k := by
  have h (hm : i.residue = j.residue) :
      SequentiallyMeldable (move (sequenceHand σ) i j) ↔
        ∀ k : SeqStart n, shiftedStart i.number j.number (k.val + 1) → 1 ≤ σ k := by
    rw [move_eq_sequenceHand_add σ hij hm, sequentiallyMeldable_sequenceHand_iff]
    constructor
    · intro hp k hk
      have hkp := hp k
      have hn : ¬ shiftedStart i.number j.number k.val := by
        unfold shiftedStart at hk ⊢
        omega
      simp only [Pi.add_apply, moveSequences_apply, hn, hk, ite_false, ite_true,
        Pi.zero_apply] at hkp
      omega
    · intro hp k
      have hk₀ : 0 ≤ σ k := hσ k
      simp only [Pi.add_apply, moveSequences_apply, Pi.zero_apply]
      by_cases hk : shiftedStart i.number j.number (k.val + 1)
      · specialize hp k hk
        simp only [hk, ite_true]
        split <;> omega
      · simp only [hk, ite_false]
        split <;> omega
  exact ⟨fun he => ⟨move_residue_eq σ he, (h (move_residue_eq σ he)).mp he⟩,
    fun ⟨hm, hp⟩ => (h hm).mpr hp⟩

/-- A move to the left preserves sequential meldability exactly when the ranks are congruent
and every sequence to be shifted left was present. -/
public theorem sequentiallyMeldable_move_left_iff {σ : SeqStart n → ℤ} (hσ : 0 ≤ σ)
    {i j : Rank n} (hji : j ≤ i) :
    SequentiallyMeldable (move (sequenceHand σ) i j) ↔ i.residue = j.residue ∧
      ∀ k : SeqStart n, shiftedStart j.number i.number k.val → 1 ≤ σ k := by
  have h (hm : i.residue = j.residue) :
      SequentiallyMeldable (move (sequenceHand σ) i j) ↔
        ∀ k : SeqStart n, shiftedStart j.number i.number k.val → 1 ≤ σ k := by
    rw [move_eq_sequenceHand_sub σ hji hm, sequentiallyMeldable_sequenceHand_iff]
    constructor
    · intro hp k hk
      have hkp := hp k
      have hn : ¬ shiftedStart j.number i.number (k.val + 1) := by
        unfold shiftedStart at hk ⊢
        omega
      simp only [Pi.sub_apply, moveSequences_apply, hn, hk, ite_false, ite_true,
        Pi.zero_apply] at hkp
      omega
    · intro hp k
      have hk₀ : 0 ≤ σ k := hσ k
      simp only [Pi.sub_apply, moveSequences_apply, Pi.zero_apply]
      by_cases hk : shiftedStart j.number i.number k.val
      · specialize hp k hk
        simp only [hk, ite_true]
        split <;> omega
      · simp only [hk, ite_false]
        split <;> omega
  exact ⟨fun he => ⟨move_residue_eq σ he, (h (move_residue_eq σ he)).mp he⟩,
    fun ⟨hm, hp⟩ => (h hm).mpr hp⟩

end Ninegates
