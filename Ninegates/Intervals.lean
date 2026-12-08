/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Meld

/-!
# Intervals tiled by sequences

A hand with one tile at each rank in an interval is sequentially meldable when
the interval length is a multiple of three. These tilings are used for the fixed
class draws in the classification and for the minimal waits in *Beyond Nine Gates*.
-/

namespace Ninegates

/-- One tile at each rank in the one-based interval `[start, start + length)`. -/
@[expose] public def Hand.rankInterval (n start length : ℕ) : Hand n :=
  fun i ↦ if start ≤ i.number ∧ i.number < start + length then 1 else 0

/-- The interval containing every rank once. -/
@[expose] public def Hand.allRanks (n : ℕ) : Hand n := fun _ ↦ 1

@[simp] public theorem Hand.allRanks_apply {n : ℕ} (i : Rank n) : allRanks n i = 1 := rfl

@[simp] public theorem Hand.rankInterval_apply {n : ℕ} (start length : ℕ) (i : Rank n) :
    rankInterval n start length i =
      if start ≤ i.number ∧ i.number < start + length then 1 else 0 := rfl

@[simp] public theorem Hand.rankInterval_all (n : ℕ) :
    rankInterval n 1 (3 * n) = allRanks n := by
  funext i
  rw [rankInterval_apply, allRanks_apply, ite_eq_left]
  have h₁ := i.number_pos
  have h₂ := i.number_le
  omega

/-- The placement of consecutive sequences tiling a rank interval. -/
@[expose] public def intervalPlacement (n start count : ℕ) : SeqStart n → ℤ :=
  fun s ↦ if start ≤ s.val + 1 ∧ s.val + 1 < start + 3 * count ∧ (s.val + 1 - start) % 3 = 0
    then 1 else 0

private theorem seqAt_intervalPlacement {n start count k : ℕ} (hstart : 0 < start)
    (hend : start + 3 * count ≤ 3 * n + 1) :
    seqAt (intervalPlacement n start count) k =
      if start ≤ k ∧ k < start + 3 * count ∧ (k - start) % 3 = 0 then 1 else 0 := by
  cases k with
  | zero => simp [Nat.not_le_of_lt hstart]
  | succ k =>
    by_cases hk : k < 3 * n - 2
    · simp only [seqAt, dite_eq_left hk, intervalPlacement]
    · simp only [seqAt, dite_eq_right hk]
      split_ifs <;> omega

/-- The consecutive sequence placement gives one tile per rank of the specified interval. -/
public theorem sequenceHand_intervalPlacement {n start count : ℕ} (hstart : 0 < start)
    (hend : start + 3 * count ≤ 3 * n + 1) :
    sequenceHand (intervalPlacement n start count) = Hand.rankInterval n start (3 * count) := by
  funext i
  have hi := i.number_pos
  simp only [sequenceHand_apply, Hand.rankInterval_apply, seqAt_intervalPlacement hstart hend]
  split_ifs <;> omega

/-- An interval of length divisible by three is tiled by consecutive sequences. -/
public theorem sequentiallyMeldable_rankInterval {n start length : ℕ} (hstart : 0 < start)
    (hend : start + length ≤ 3 * n + 1) (hdiv : 3 ∣ length) :
    SequentiallyMeldable (Hand.rankInterval n start length) := by
  obtain ⟨count, rfl⟩ := hdiv
  refine ⟨intervalPlacement n start count, ?_, sequenceHand_intervalPlacement hstart hend⟩
  intro s
  simp only [Pi.zero_apply, intervalPlacement, apply_ite]
  split
  · exact (by decide : (0 : ℤ) ≤ 1)
  · exact le_rfl

/-- One tile of each rank is sequentially meldable. -/
public theorem sequentiallyMeldable_allRanks (n : ℕ) :
    SequentiallyMeldable (Hand.allRanks n) := by
  rw [← Hand.rankInterval_all]
  apply sequentiallyMeldable_rankInterval <;> omega

end Ninegates
