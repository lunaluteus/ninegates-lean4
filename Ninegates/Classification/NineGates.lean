/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Classification.Families
public import Ninegates.Classification.OrderOne
public import Ninegates.Congruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-!
# Draw-pair relation of Nine Gates

The endpoints contribute two extra tiles each to the interval of all ranks.
This identifies the fixed class and, together with full-sidedness, determines
the exact draw-pair relation from Example 18 of *Beyond Nine Gates* (arXiv:2611.06944).
-/

namespace Ninegates

variable {n : ℕ}

/-- The generalized Nine Gates hand has three tiles at each endpoint and one at every
interior rank. -/
@[expose] public def nineGatesHand (n : ℕ) : Hand n :=
  fun i => if i.number = 1 ∨ i.number = 3 * n then 3 else 1

private theorem nineGatesHand_eq_allRanks_add_pairs (hn : 0 < n) :
    nineGatesHand n = Hand.allRanks n + Hand.pair ⟨0, by omega⟩ +
      Hand.pair ⟨3 * n - 1, by omega⟩ := by
  funext i
  have hi := i.number_le
  simp only [nineGatesHand, Pi.add_apply, Hand.allRanks_apply, Hand.pair_apply, Fin.ext_iff,
    Rank.number] at hi ⊢
  split_ifs <;> omega

/-- For order at least two, Nine Gates is represented by family A. -/
public theorem nineGatesHand_eq_familyA (hn : 2 ≤ n) :
    nineGatesHand n = familyHand n hn .a := by
  funext i
  have hi₀ := i.number_pos
  have hi₁ := i.number_le
  simp only [nineGatesHand, familyHand, classifyFamilyTwo, Pi.add_apply, Hand.rankInterval_apply,
    Hand.triplet_apply, Fin.ext_iff, Rank.number] at hi₀ hi₁ ⊢
  split_ifs <;> omega

private theorem nineGatesHand_one :
    nineGatesHand 1 = orderOneWait ⟨1, by decide⟩ true := by
  funext i
  fin_cases i <;> decide

/-- Nine Gates is a full-sided wait of meld count `n + 1` at every positive order. -/
public theorem fullSidedWait_nineGatesHand (hn : 0 < n) :
    FullSidedWait (nineGatesHand n) (n + 1) := by
  by_cases hn' : 2 ≤ n
  · rw [nineGatesHand_eq_familyA hn']
    exact fullSidedWait_familyHand hn' .a
  · obtain rfl : n = 1 := by omega
    rw [nineGatesHand_one]
    exact fullSidedWait_orderOneWait _ _

private theorem rankSum_nineGatesHand_mod (hn : 0 < n) :
    (nineGatesHand n).rankSum % 3 = 2 := by
  have h := (sequentiallyMeldable_allRanks n).meldable.rankSum_mod
  rw [nineGatesHand_eq_allRanks_add_pairs hn, Hand.rankSum_add, Hand.rankSum_add,
    Hand.rankSum_pair, Hand.rankSum_pair]
  simp only [Rank.number]
  omega

/-- The fixed residue class of the generalized Nine Gates hand is class 2. -/
public theorem fixedClass_nineGatesHand (hn : 0 < n) :
    (nineGatesHand n).fixedClass = 2 := by
  apply Fin.ext
  simp only [Hand.fixedClass, rankSum_nineGatesHand_mod hn]
  rfl

private theorem drawPair_nineGatesHand_forward (hn : 0 < n) {i j : Rank n}
    (h : DrawPair (nineGatesHand n) i j) :
    (i.number % 3 = 0 ∧ j.number = 1) ∨
      (i.number % 3 = 1 ∧ j.number = 3 * n) ∨
      (i.number % 3 = 2 ∧ j.number = i.number) := by
  have hm := h.rankSum_mod
  have hs := rankSum_nineGatesHand_mod hn
  by_cases he : i = j
  · subst j
    exact Or.inr (Or.inr ⟨by omega, rfl⟩)
  · have hp := h.two_le he
    have hj : j.number = 1 ∨ j.number = 3 * n := by
      by_contra hno
      simp only [nineGatesHand, hno, ite_false] at hp
      omega
    rcases hj with hj | hj
    · exact Or.inl ⟨by omega, hj⟩
    · exact Or.inr (Or.inl ⟨by omega, hj⟩)

/-- The interchanging classes pair at the opposite endpoint, and class 2 pairs at the drawn rank. -/
public theorem drawPair_nineGatesHand_iff (hn : 0 < n) (i j : Rank n) :
    DrawPair (nineGatesHand n) i j ↔
      (i.number % 3 = 0 ∧ j.number = 1) ∨
      (i.number % 3 = 1 ∧ j.number = 3 * n) ∨
      (i.number % 3 = 2 ∧ j.number = i.number) := by
  refine ⟨drawPair_nineGatesHand_forward hn, ?_⟩
  intro hj
  obtain ⟨k, hk⟩ := (fullSidedWait_nineGatesHand hn).draw i
  have hf := drawPair_nineGatesHand_forward hn hk
  have he : j.number = k.number := by
    rcases hj with hj | hj | hj <;> rcases hf with hf | hf | hf <;> omega
  exact Rank.number_injective he ▸ hk

end Ninegates
