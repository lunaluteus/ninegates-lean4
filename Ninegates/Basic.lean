/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int

/-!
# Ranks and virtual hands

Ranks are numbered from 1 to `3 * n` in the paper *Beyond Nine Gates*
(arXiv:2611.06944). A rank is represented by a zero-based `Fin` index, while
`Rank.number` recovers its one-based number for congruences and rank sums.
-/

namespace Ninegates

/-- A rank in a suit with `3 * n` ranks. -/
public abbrev Rank (n : ℕ) := Fin (3 * n)

/-- A virtual hand has an integer multiplicity at each rank.
It represents a hand when all multiplicities are nonnegative. -/
public abbrev Hand (n : ℕ) := Rank n → ℤ

variable {n : ℕ}

namespace Rank

/-- The one-based number of a rank. -/
@[expose] public def number (i : Rank n) : ℕ := i.val + 1

/-- The residue of the one-based rank number modulo three. -/
@[expose] public def residue (i : Rank n) : Fin 3 :=
  ⟨i.number % 3, Nat.mod_lt _ (by decide)⟩

@[simp] public theorem number_pos (i : Rank n) : 0 < i.number := by
  simp [number]

public theorem number_le (i : Rank n) : i.number ≤ 3 * n := by
  have := i.isLt
  unfold number
  omega

public theorem number_injective : Function.Injective (number (n := n)) := by
  intro i j h
  apply Fin.ext
  exact Nat.add_right_cancel h

@[simp] public theorem number_rev (i : Rank n) : number i.rev = 3 * n + 1 - i.number := by
  have := i.isLt
  simp [number, Fin.val_rev]
  omega

/-- Ranks three apart have the same residue. -/
public theorem residue_eq_of_add_three {i j : Rank n} (h : j.number = i.number + 3) :
    i.residue = j.residue := by
  apply Fin.ext
  simp only [Rank.residue, h]
  omega

/-- Reversal preserves equality of rank residues. -/
public theorem residue_rev_eq {i j : Rank n} (h : i.residue = j.residue) :
    Rank.residue i.rev = Rank.residue j.rev := by
  have hmod := congrArg Fin.val h
  have hi := i.number_le
  have hj := j.number_le
  apply Fin.ext
  simp only [Rank.residue, Rank.number_rev] at hmod ⊢
  omega

public theorem residue_surjective (hn : 0 < n) :
    Function.Surjective (residue (n := n)) := by
  intro r
  by_cases hr : r.val = 0
  · refine ⟨⟨2, by omega⟩, Fin.ext ?_⟩
    simp [residue, number, hr]
  · have := r.isLt
    refine ⟨⟨r.val - 1, by omega⟩, Fin.ext ?_⟩
    simp only [residue, number]
    omega

end Rank

namespace Hand

/-- Read a virtual hand at a one-based rank, returning zero outside the suit. -/
@[expose] public def atRank (c : Hand n) (k : ℕ) : ℤ :=
  if h : k - 1 < 3 * n ∧ 0 < k then c ⟨k - 1, h.1⟩ else 0

@[simp] public theorem atRank_number (c : Hand n) (i : Rank n) :
    c.atRank i.number = c i := by
  have hi : i.number - 1 < 3 * n := by simp [Rank.number]
  rw [atRank, dite_eq_left ⟨hi, i.number_pos⟩]
  congr

@[simp] public theorem atRank_zero (c : Hand n) : c.atRank 0 = 0 := by
  simp [atRank]

public theorem atRank_eq_zero_of_lt (c : Hand n) {k : ℕ} (hk : 3 * n < k) :
    c.atRank k = 0 := by
  rw [atRank, dite_eq_right]
  omega

@[simp] public theorem atRank_add (c d : Hand n) (k : ℕ) :
    (c + d).atRank k = c.atRank k + d.atRank k := by
  unfold atRank
  split <;> simp

@[simp] public theorem atRank_sub (c d : Hand n) (k : ℕ) :
    (c - d).atRank k = c.atRank k - d.atRank k := by
  unfold atRank
  split <;> simp

/-- The total size of a virtual hand. -/
@[expose] public def size (c : Hand n) : ℤ := ∑ i, c i

/-- Pointwise ordered hands of the same size are equal. -/
public theorem eq_of_le_of_size_eq {a b : Hand n} (hle : a ≤ b) (he : a.size = b.size) :
    a = b := by
  funext i
  exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ ↦ hle j)).mp he i
    (Finset.mem_univ i)

/-- A hand of nonzero size has positive order. -/
public theorem order_pos_of_size_ne_zero (c : Hand n) (hsize : c.size ≠ 0) : 0 < n := by
  by_contra hn
  obtain rfl : n = 0 := by omega
  simp [size] at hsize

/-- The sum of one-based ranks weighted by their multiplicities. -/
@[expose] public def rankSum (c : Hand n) : ℤ := ∑ i, (i.number : ℤ) * c i

/-- The number of tiles in a residue class, counted with signed multiplicity. -/
@[expose] public def classSize (c : Hand n) (r : Fin 3) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Rank n => i.residue = r), c i

/-- One tile at the specified rank. -/
@[expose] public def tile (i : Rank n) : Hand n := fun j => if j = i then 1 else 0

/-- Two tiles at the same rank. -/
@[expose] public def pair (i : Rank n) : Hand n := 2 • tile i

/-- Three tiles at the same rank. -/
@[expose] public def triplet (i : Rank n) : Hand n := 3 • tile i

/-- Reverse the order of the ranks in a virtual hand. -/
@[expose] public def reverse (c : Hand n) : Hand n := fun i => c i.rev

@[simp] public theorem reverse_reverse (c : Hand n) : c.reverse.reverse = c := by
  funext i
  simp [reverse]

@[simp] public theorem reverse_add (c d : Hand n) :
    (c + d).reverse = c.reverse + d.reverse := rfl

@[simp] public theorem reverse_sub (c d : Hand n) :
    (c - d).reverse = c.reverse - d.reverse := rfl

@[simp] public theorem tile_apply (i j : Rank n) : tile i j = if j = i then 1 else 0 := rfl

@[simp] public theorem pair_apply (i j : Rank n) : pair i j = if j = i then 2 else 0 := by
  by_cases h : j = i <;> simp [pair, h]

@[simp] public theorem triplet_apply (i j : Rank n) :
    triplet i j = if j = i then 3 else 0 := by
  by_cases h : j = i <;> simp [triplet, h]

@[simp] public theorem atRank_tile (i : Rank n) (k : ℕ) :
    (tile i).atRank k = if k = i.number then 1 else 0 := by
  by_cases h : k = i.number
  · simp [h]
  · rw [ite_eq_right h, atRank]
    split
    · rename_i hk
      rw [tile_apply, ite_eq_right]
      intro he
      apply h
      have hi := congrArg Rank.number he
      simp [Rank.number] at hi ⊢
      omega
    · rfl

@[simp] public theorem reverse_tile (i : Rank n) : (tile i).reverse = tile i.rev := by
  funext j
  simp [reverse, Fin.rev_eq_iff]

@[simp] public theorem reverse_pair (i : Rank n) : (pair i).reverse = pair i.rev := by
  simp only [pair, two_nsmul, reverse_add, reverse_tile]

@[simp] public theorem reverse_triplet (i : Rank n) : (triplet i).reverse = triplet i.rev := by
  simp only [triplet, three_nsmul, reverse_add, reverse_tile]

@[simp] public theorem size_add (c d : Hand n) : (c + d).size = c.size + d.size :=
  Finset.sum_add_distrib

@[simp] public theorem size_sub (c d : Hand n) : (c - d).size = c.size - d.size :=
  Finset.sum_sub_distrib c d

@[simp] public theorem size_tile (i : Rank n) : (tile i).size = 1 := by
  simp [size, tile]

@[simp] public theorem size_pair (i : Rank n) : (pair i).size = 2 := by
  simp only [pair, two_nsmul, size_add, size_tile]
  decide

@[simp] public theorem size_triplet (i : Rank n) : (triplet i).size = 3 := by
  simp only [triplet, three_nsmul, size_add, size_tile]
  decide

@[simp] public theorem rankSum_add (c d : Hand n) : (c + d).rankSum = c.rankSum + d.rankSum := by
  unfold rankSum
  simp only [Pi.add_apply]
  simp_rw [Int.mul_add]
  exact Finset.sum_add_distrib

@[simp] public theorem rankSum_sub (c d : Hand n) : (c - d).rankSum = c.rankSum - d.rankSum := by
  unfold rankSum
  simp only [Pi.sub_apply]
  simp_rw [Int.mul_sub]
  exact Finset.sum_sub_distrib _ _

@[simp] public theorem rankSum_tile (i : Rank n) : (tile i).rankSum = i.number := by
  simp [rankSum, tile, mul_ite]

@[simp] public theorem rankSum_pair (i : Rank n) : (pair i).rankSum = 2 * i.number := by
  simp only [pair, two_nsmul, rankSum_add, rankSum_tile]
  omega

@[simp] public theorem classSize_add (c d : Hand n) (r : Fin 3) :
    (c + d).classSize r = c.classSize r + d.classSize r :=
  Finset.sum_add_distrib

@[simp] public theorem classSize_sub (c d : Hand n) (r : Fin 3) :
    (c - d).classSize r = c.classSize r - d.classSize r :=
  Finset.sum_sub_distrib c d

@[simp] public theorem classSize_tile (i : Rank n) (r : Fin 3) :
    (tile i).classSize r = if i.residue = r then 1 else 0 := by
  simp [classSize, tile, Finset.sum_ite_eq']

@[simp] public theorem classSize_pair (i : Rank n) (r : Fin 3) :
    (pair i).classSize r = if i.residue = r then 2 else 0 := by
  simp only [pair, two_nsmul, classSize_add, classSize_tile]
  split <;> decide

@[simp] public theorem classSize_triplet (i : Rank n) (r : Fin 3) :
    (triplet i).classSize r = if i.residue = r then 3 else 0 := by
  simp only [triplet, three_nsmul, classSize_add, classSize_tile]
  split <;> decide

end Hand
end Ninegates
