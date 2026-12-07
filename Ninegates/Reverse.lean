/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Wait
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reversing ranks

Reversing the ranks preserves sequences, triplets and the winning condition.
The paper *Beyond Nine Gates* (arXiv:2611.06944) uses this symmetry in the
tile-moving proofs and the classification of full-sided waits.
-/

namespace Ninegates

variable {n m : ℕ} {c : Hand n} {i j : Rank n}

@[simp] public theorem Hand.size_reverse (c : Hand n) : c.reverse.size = c.size :=
  Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl

public theorem Hand.rankSum_reverse (c : Hand n) :
    c.reverse.rankSum = (3 * (n : ℤ) + 1) * c.size - c.rankSum := by
  calc
    c.reverse.rankSum = ∑ i, (Rank.number i.rev : ℤ) * c i := by
      apply Fintype.sum_equiv Fin.revPerm
      intro i
      simp [Hand.reverse]
    _ = (3 * (n : ℤ) + 1) * c.size - c.rankSum := by
      rw [Hand.size, Hand.rankSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.number_le
      have hnum : (Rank.number i.rev : ℤ) = 3 * (n : ℤ) + 1 - i.number := by
        rw [Rank.number_rev]
        omega
      rw [hnum, Int.sub_mul]

private theorem seqRank_rev (s : SeqStart n) (k : Fin 3) :
    seqRank s.rev k.rev = (seqRank s k).rev := by
  apply Fin.ext
  have hs := s.isLt
  have hk := k.isLt
  simp only [seqRank, Fin.val_rev]
  omega

@[simp] public theorem reverse_sequence (s : SeqStart n) :
    (sequence s).reverse = sequence s.rev := by
  funext i
  unfold sequence Hand.reverse
  simp only [Finset.sum_apply]
  apply Fintype.sum_equiv Fin.revPerm
  intro k
  simp only [Fin.revPerm_apply, seqRank_rev, Hand.tile_apply, Fin.rev_eq_iff]

/-- Reversal reflects the sequence starts and preserves their coefficients. -/
public theorem reverse_sequenceHand (σ : SeqStart n → ℤ) :
    (sequenceHand σ).reverse = sequenceHand (fun k => σ k.rev) := by
  funext i
  unfold sequenceHand Hand.reverse
  simp only [Finset.sum_apply, Pi.smul_apply]
  apply Fintype.sum_equiv Fin.revPerm
  intro k
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  rw [← reverse_sequence]
  rfl

public theorem SequentiallyMeldable.reverse (h : SequentiallyMeldable c) :
    SequentiallyMeldable c.reverse := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact ⟨fun k => σ k.rev, fun k => hσ k.rev, (reverse_sequenceHand σ).symm⟩

public theorem Meldable.reverse (h : Meldable c) : Meldable c.reverse := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨⟨fun k => p.seq k.rev, fun k => p.trip k.rev⟩, ⟨?_, ?_⟩, ?_⟩
  · exact fun k => hp.1 k.rev
  · exact fun k => hp.2 k.rev
  · funext i
    have hs := congrFun (reverse_sequenceHand p.seq) i
    simp only [Hand.reverse] at hs
    simp only [MeldPlacement.hand, Hand.reverse, ← hs]

public theorem DrawPair.reverse (h : DrawPair c i j) :
    DrawPair c.reverse i.rev j.rev := by
  have hr := Meldable.reverse h
  simpa only [DrawPair, Hand.reverse_add, Hand.reverse_sub, Hand.reverse_tile,
    Hand.reverse_pair] using hr

public theorem FullSidedWait.reverse (h : FullSidedWait c m) : FullSidedWait c.reverse m where
  nonneg i := h.nonneg i.rev
  size_eq := c.size_reverse.trans h.size_eq
  draw i := by
    obtain ⟨j, hj⟩ := h.draw i.rev
    exact ⟨j.rev, by simpa only [Fin.rev_rev] using hj.reverse⟩

end Ninegates
