/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Intervals
public import Ninegates.Classification.Sizes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Full-sided waits with three ranks

The six smallest waits in order one are the two forms described in
*Beyond Nine Gates* (arXiv:2611.06944), with any of the three ranks as the fixed
rank. Every order-one wait is one of these six plus a meldable hand.
-/

namespace Ninegates

/-- An order-one wait with fixed rank `p`. Its multiplicities are either 1 at
`p` and 3 elsewhere or 3 at `p` and 2 elsewhere. -/
@[expose] public def orderOneWait (p : Rank 1) (singleFixed : Bool) : Hand 1 :=
  fun i ↦ if singleFixed then (if i = p then 1 else 3) else (if i = p then 3 else 2)

private theorem orderOneWait_size (p : Rank 1) (b : Bool) :
    (orderOneWait p b).size = 7 := by
  fin_cases p <;> cases b <;> decide

private theorem tripletPlacement_meldable {n : ℕ} (τ : Rank n → ℤ) (hτ : 0 ≤ τ) :
    Meldable (fun i ↦ 3 * τ i) := by
  refine ⟨⟨0, τ⟩, ⟨le_rfl, hτ⟩, ?_⟩
  funext i
  simp [MeldPlacement.hand]

/-- Each of the six order-one candidates is a full-sided wait with two melds. -/
public theorem fullSidedWait_orderOneWait (p : Rank 1) (b : Bool) :
    FullSidedWait (orderOneWait p b) 2 := by
  refine ⟨?_, orderOneWait_size p b, ?_⟩
  · intro i
    cases b <;> by_cases hi : i = p <;> simp [orderOneWait, hi]
  · intro i
    have hseq := (sequentiallyMeldable_allRanks 1).meldable
    by_cases hi : i = p
    · subst i
      refine ⟨p, ?_⟩
      cases b
      · have he : orderOneWait p false + Hand.tile p - Hand.pair p =
            Hand.allRanks 1 + Hand.allRanks 1 := by
          funext k
          by_cases hk : k = p <;> simp [orderOneWait, hk]
        rw [DrawPair, he]
        exact hseq.add hseq
      · let τ : Rank 1 → ℤ := fun k ↦ if k = p then 0 else 1
        have he : orderOneWait p true + Hand.tile p - Hand.pair p = fun k ↦ 3 * τ k := by
          funext k
          by_cases hk : k = p <;> simp [orderOneWait, τ, hk]
        rw [DrawPair, he]
        exact tripletPlacement_meldable τ (fun k ↦ by
          by_cases hk : k = p <;> simp [τ, hk])
    · obtain ⟨q, hqp, hqi⟩ : ∃ q : Rank 1, q ≠ p ∧ q ≠ i := by
        revert hi
        fin_cases p <;> fin_cases i <;> decide
      refine ⟨q, ?_⟩
      cases b
      · have he : orderOneWait p false + Hand.tile i - Hand.pair q =
            Hand.triplet p + Hand.triplet i := by
          funext k
          have hk : k = p ∨ k = i ∨ k = q := by
            revert hi hqp hqi
            fin_cases p <;> fin_cases i <;> fin_cases q <;> fin_cases k <;> decide
          rcases hk with hk | hk | hk <;> subst k <;>
            simp [orderOneWait, hi, Ne.symm hi, hqp, Ne.symm hqp, hqi, Ne.symm hqi]
        rw [DrawPair, he]
        exact (Meldable.triplet p).add (Meldable.triplet i)
      · have he : orderOneWait p true + Hand.tile i - Hand.pair q =
            Hand.allRanks 1 + Hand.triplet i := by
          funext k
          have hk : k = p ∨ k = i ∨ k = q := by
            revert hi hqp hqi
            fin_cases p <;> fin_cases i <;> fin_cases q <;> fin_cases k <;> decide
          rcases hk with hk | hk | hk <;> subst k <;>
            simp [orderOneWait, hi, Ne.symm hi, hqp, Ne.symm hqp, hqi, Ne.symm hqi]
        rw [DrawPair, he]
        exact hseq.add (Meldable.triplet i)

/-- All six order-one candidates are live. -/
public theorem orderOneWait_le_three (p : Rank 1) (b : Bool) (i : Rank 1) :
    orderOneWait p b i ≤ 3 := by
  cases b <;> by_cases hi : i = p <;> simp [orderOneWait, hi]

private theorem residue_injective_order_one : Function.Injective (Rank.residue (n := 1)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem classSize_eq_at_rank (c : Hand 1) (i : Rank 1) :
    c.classSize i.residue = c i := by
  unfold Hand.classSize
  rw [Finset.sum_eq_single i]
  · intro j hj hji
    have hj' : j.residue = i.residue := (Finset.mem_filter.mp hj).2
    exact (hji (residue_injective_order_one hj')).elim
  · simp

private theorem tripletMeldable_of_nonneg_of_mod_zero {n : ℕ} {c : Hand n}
    (hc : 0 ≤ c) (hmod : ∀ i, c i % 3 = 0) : Meldable c := by
  have he : c = fun i ↦ 3 * (c i / 3) := by
    funext i
    have := hmod i
    omega
  rw [he]
  exact tripletPlacement_meldable _ (fun i ↦ Int.ediv_nonneg (hc i) (by decide))

/-- Every order-one full-sided wait contains a smallest wait with a meldable difference. -/
public theorem FullSidedWait.orderOne_reduction {c : Hand 1} {m : ℕ} (h : FullSidedWait c m) :
    ∃ p b, Meldable (c - orderOneWait p b) := by
  obtain ⟨p, hp⟩ := Rank.residue_surjective (by decide : 0 < 1) c.fixedClass
  have hlo (i : Rank 1) : (if i = p then 1 else 2) ≤ c i := by
    have hh := h.classSize_lower_bound (by decide : 0 < 1) i.residue
    rw [classSize_eq_at_rank] at hh
    have he : i.residue = c.fixedClass ↔ i = p := by
      rw [← hp, residue_injective_order_one.eq_iff]
    by_cases hi : i = p
    · simpa [hi, hp] using hh
    · simpa [he, hi] using hh
  have hmod (i : Rank 1) (hi : i ≠ p) :
      c p % 3 = (c i + 1) % 3 := by
    have hix : i.residue ≠ c.fixedClass :=
      fun he ↦ hi (residue_injective_order_one (he.trans hp.symm))
    have hmod := h.classSize_modEq (by decide : 0 < 1) hix
    rw [← hp, classSize_eq_at_rank, classSize_eq_at_rank] at hmod
    exact hmod.symm
  by_cases hz : c p % 3 = 0
  · refine ⟨p, false, tripletMeldable_of_nonneg_of_mod_zero ?_ ?_⟩
    · intro i
      have hl := hlo i
      by_cases hi : i = p
      · subst i
        simp [orderOneWait] at hl ⊢
        omega
      · simpa [orderOneWait, hi, sub_nonneg] using hl
    · intro i
      by_cases hi : i = p
      · subst i
        simp [orderOneWait]
        omega
      · have := hmod i hi
        simp [orderOneWait, hi]
        omega
  · by_cases ho : c p % 3 = 1
    · refine ⟨p, true, tripletMeldable_of_nonneg_of_mod_zero ?_ ?_⟩
      · intro i
        have hl := hlo i
        by_cases hi : i = p
        · simpa [orderOneWait, hi, sub_nonneg] using hl
        · have := hmod i hi
          simp [orderOneWait, hi] at hl ⊢
          omega
      · intro i
        by_cases hi : i = p
        · subst i
          simp [orderOneWait]
          omega
        · have := hmod i hi
          simp [orderOneWait, hi]
          omega
    · refine ⟨p, true, ?_⟩
      have hd : Meldable (c - orderOneWait p true - Hand.allRanks 1) := by
        refine tripletMeldable_of_nonneg_of_mod_zero ?_ ?_
        · intro i
          have hl := hlo i
          by_cases hi : i = p
          · subst i
            simp [orderOneWait] at hl ⊢
            omega
          · have := hmod i hi
            simp [orderOneWait, hi] at hl ⊢
            omega
        · intro i
          by_cases hi : i = p
          · subst i
            simp [orderOneWait]
            omega
          · have := hmod i hi
            simp [orderOneWait, hi]
            omega
      simpa using hd.add (sequentiallyMeldable_allRanks 1).meldable

/-- The six order-one candidates exhaust the full-sided waits with two melds. -/
public theorem fullSidedWait_order_one_iff {c : Hand 1} :
    FullSidedWait c 2 ↔ ∃ p b, c = orderOneWait p b := by
  constructor
  · intro h
    obtain ⟨p, b, hm⟩ := h.orderOne_reduction
    have hz : (c - orderOneWait p b).size = 0 := by
      simp [h.size_eq, orderOneWait_size]
    have he : c - orderOneWait p b = 0 := by
      funext i
      have hi := hm.nonneg i
      have hle : (c - orderOneWait p b) i ≤ (c - orderOneWait p b).size :=
        Finset.single_le_sum (fun j _ ↦ hm.nonneg j) (Finset.mem_univ i)
      rw [hz] at hle
      exact le_antisymm hle hi
    exact ⟨p, b, sub_eq_zero.mp he⟩
  · rintro ⟨p, b, rfl⟩
    exact fullSidedWait_orderOneWait p b

/-- The three fixed ranks and two multiplicity patterns give six distinct hands. -/
public theorem orderOneWait_injective :
    Function.Injective (fun p : Rank 1 × Bool ↦ orderOneWait p.1 p.2) := by
  rintro ⟨p, b⟩ ⟨q, b'⟩ h
  have hp := congrFun h p
  have hq := congrFun h q
  by_cases hpq : p = q
  · subst q
    cases b <;> cases b' <;> simp [orderOneWait] at hp ⊢
  · cases b <;> cases b' <;> simp [orderOneWait, hpq, Ne.symm hpq] at hp hq

/-- In order one, all full-sided waits with two melds are live. -/
public theorem liveFullSidedWait_order_one_iff {c : Hand 1} :
    LiveFullSidedWait c 2 ↔ ∃ p b, c = orderOneWait p b := by
  rw [liveFullSidedWait_iff, fullSidedWait_order_one_iff]
  constructor
  · exact And.left
  · rintro ⟨p, b, rfl⟩
    exact ⟨⟨p, b, rfl⟩, orderOneWait_le_three p b⟩

end Ninegates
