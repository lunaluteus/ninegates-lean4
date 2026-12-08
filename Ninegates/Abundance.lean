/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Congruence
import Mathlib.Tactic.SplitIfs

/-!
# Abundance of full-sided waits

Every congruence-compatible pair works when the hand has at least two tiles
for every possible sequence through each rank. This is the abundance
criterion from *Beyond Nine Gates* (arXiv:2611.06944).
-/

namespace Ninegates

variable {n : ℕ} {c : Hand n}

/-- The size fixes the meld count when every rank has a winning draw. -/
public theorem exists_fullSidedWait_of_draws (hn : 0 < n) (hc : 0 ≤ c)
    (h : ∀ i, ∃ j, DrawPair c i j) : ∃ m, FullSidedWait c m := by
  let i : Rank n := ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := h i
  have hd : Meldable (c + Hand.tile i - Hand.pair j) := hj
  have hnonneg := hd.size_nonneg
  obtain ⟨k, hk⟩ := hd.size_dvd
  simp only [Hand.size_add, Hand.size_sub, Hand.size_tile, Hand.size_pair] at hnonneg hk
  refine ⟨k.toNat, hc, ?_, h⟩
  omega

/-- A rankwise upper bound on the contribution of canonical sequences. -/
@[expose] public def Hand.abundanceFloor (n : ℕ) : Hand n :=
  fun i ↦ if i.number = 1 ∨ i.number = 3 * n then 2
    else if i.number = 2 ∨ i.number = 3 * n - 1 then 4 else 6

private theorem seqAt_two (k : ℕ) :
    seqAt (fun _ : SeqStart n ↦ 2) k = if 0 < k ∧ k ≤ 3 * n - 2 then 2 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases h : k < 3 * n - 2
    · simp only [seqAt, dite_eq_left h]
      split_ifs <;> omega
    · simp only [seqAt, dite_eq_right h]
      split_ifs <;> omega

/-- The abundance threshold is two at the boundaries, four next to either
boundary, and six elsewhere. -/
public theorem Hand.abundanceFloor_apply (i : Rank n) :
    abundanceFloor n i =
      if i.number = 1 ∨ i.number = 3 * n then 2
      else if i.number = 2 ∨ i.number = 3 * n - 1 then 4 else 6 := rfl

private theorem sequenceHand_two_le_abundanceFloor (n : ℕ) :
    sequenceHand (fun _ : SeqStart n ↦ 2) ≤ Hand.abundanceFloor n := by
  intro i
  have h₁ := i.number_pos
  have h₂ := i.number_le
  simp only [Hand.abundanceFloor_apply, sequenceHand_apply, seqAt_two]
  split_ifs <;> omega

private theorem canonical_seqAt_le_floor {p : MeldPlacement n} (hp : p.Canonical) (k : ℕ) :
    seqAt p.seq k ≤ seqAt (fun _ : SeqStart n ↦ 2) k := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases h : k < 3 * n - 2
    · have hh := (hp ⟨k, h⟩).2
      simp only [seqAt, dite_eq_left h]
      omega
    · simp [seqAt, h]

/-- Every pair with the required rank sum works in a hand above the abundance threshold. -/
public theorem drawPair_of_abundanceFloor_le (hc : Hand.abundanceFloor n ≤ c)
    (hsize : c.size % 3 = 1) {i j : Rank n}
    (hsum : (c.rankSum + i.number + j.number) % 3 = 0) : DrawPair c i j := by
  let d := c + Hand.tile i - Hand.pair j
  have hv : VirtuallyMeldable d := by
    apply (virtuallyMeldable_iff_size_rankSum d).mpr
    simp only [d, Hand.size_add, Hand.size_sub, Hand.size_tile, Hand.size_pair,
      Hand.rankSum_add, Hand.rankSum_sub, Hand.rankSum_tile, Hand.rankSum_pair]
    constructor <;> omega
  obtain ⟨p, ⟨hp, hpd⟩, _⟩ := hv.existsUnique_canonical
  refine ⟨p, ⟨fun s ↦ (hp s).1, fun k ↦ ?_⟩, hpd⟩
  have hb : sequenceHand p.seq k ≤ c k := by
    calc
      sequenceHand p.seq k ≤ sequenceHand (fun _ : SeqStart n ↦ 2) k := by
        simp only [sequenceHand_apply]
        exact add_le_add
          (add_le_add (canonical_seqAt_le_floor hp _) (canonical_seqAt_le_floor hp _))
          (canonical_seqAt_le_floor hp _)
      _ ≤ Hand.abundanceFloor n k := sequenceHand_two_le_abundanceFloor n k
      _ ≤ c k := hc k
  have he := congrFun hpd k
  simp only [MeldPlacement.hand, d, Pi.add_apply, Pi.sub_apply, Hand.tile_apply, Hand.pair_apply]
    at he
  simp only [Pi.zero_apply]
  split_ifs at he <;> omega

/-- Every sufficiently large hand whose size is one modulo three is a full-sided wait. -/
public theorem fullSidedWait_of_abundanceFloor_le (hn : 0 < n)
    (hc : Hand.abundanceFloor n ≤ c) (hsize : c.size % 3 = 1) :
    ∃ m, FullSidedWait c m := by
  have hnonneg : 0 ≤ sequenceHand (fun _ : SeqStart n ↦ 2) :=
    sequenceHand_nonneg (fun _ ↦ (by decide : (0 : ℤ) ≤ 2))
  refine exists_fullSidedWait_of_draws hn
    (hnonneg.trans ((sequenceHand_two_le_abundanceFloor n).trans hc)) (fun i ↦ ?_)
  obtain ⟨j, hj⟩ := Rank.residue_surjective hn (c.partnerClass i.residue)
  refine ⟨j, drawPair_of_abundanceFloor_le hc hsize ?_⟩
  have hs := c.fixedClass_val
  have hslt := c.fixedClass.isLt
  simp only [Fin.ext_iff, Hand.partnerClass, Rank.residue] at hj
  omega

end Ninegates
