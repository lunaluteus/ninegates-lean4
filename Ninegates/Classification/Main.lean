/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Classification.FixedTwo
public import Ninegates.Classification.FixedOne
public import Ninegates.Classification.OrderOne
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Classification of full-sided waits

The two interchanging pair ranks force sequences in their common remainder.
Counting the forced starts determines the hand in each fixed class, following
the proof of Theorem 1 in *Beyond Nine Gates* (arXiv:2611.06944).
-/

namespace Ninegates

variable {n : ℕ} {c : Hand n}

/-- For order at least two the full-sided waits of meld count `n + 1` are exactly
families A, B, B', C, C', D, D', and E. -/
public theorem fullSidedWait_n_plus_one_iff (hn : 2 ≤ n) :
    FullSidedWait c (n + 1) ↔ ∃ f : Family, c = familyHand n hn f := by
  constructor
  · intro h
    by_cases h₂ : c.fixedClass = 2
    · exact fullSidedWait_fixedTwo hn h h₂
    · by_cases h₁ : c.fixedClass = 1
      · obtain ⟨b, hb⟩ := fullSidedWait_fixedOne hn h h₁
        obtain ⟨f, hf⟩ := exists_familyHand_eq_classifyFamilyOne hn b
        exact ⟨f, hb.trans hf.symm⟩
      · have hfix : c.fixedClass = 0 := by
          apply Fin.ext
          have hh := c.fixedClass.isLt
          have h₁' : c.fixedClass.val ≠ 1 := fun e => h₁ (Fin.ext e)
          have h₂' : c.fixedClass.val ≠ 2 := fun e => h₂ (Fin.ext e)
          simp only [Fin.val_zero]
          omega
        have hr : c.reverse.fixedClass = 1 := by
          apply Fin.ext
          rw [c.fixedClass_reverse (by rw [h.size_eq]; omega), hfix]
          decide
        obtain ⟨b, hb⟩ := fullSidedWait_fixedOne hn h.reverse hr
        have hbr := congrArg Hand.reverse hb
        cases b
        · exact ⟨.cRev, by simpa only [Hand.reverse_reverse, familyHand] using hbr⟩
        · exact ⟨.dRev, by simpa only [Hand.reverse_reverse, familyHand] using hbr⟩
  · rintro ⟨f, rfl⟩
    exact fullSidedWait_familyHand hn f

/-- Family A is the unique live full-sided wait of meld count `n + 1`
at every order at least two. -/
public theorem liveFullSidedWait_n_plus_one_iff (hn : 2 ≤ n) :
    LiveFullSidedWait c (n + 1) ↔ c = familyHand n hn .a := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := (fullSidedWait_n_plus_one_iff hn).mp h.1
    rw [(liveFullSidedWait_familyHand_iff hn f).mp h]
  · rintro rfl
    exact (liveFullSidedWait_familyHand_iff hn .a).mpr rfl

/-- All classified hands of order at least two respect the four-copy bound. -/
public theorem FullSidedWait.multiplicity_le_four (h : FullSidedWait c (n + 1))
    (hn : 2 ≤ n) (i : Rank n) : c i ≤ 4 := by
  obtain ⟨f, rfl⟩ := (fullSidedWait_n_plus_one_iff hn).mp h
  exact familyHand_le_four hn f i

/-- There are exactly eight full-sided waits of order at least two and meld count
`n + 1`. -/
public theorem card_fullSidedWait_n_plus_one (hn : 2 ≤ n) :
    Nat.card {d : Hand n // FullSidedWait d (n + 1)} = 8 := by
  let f (k : Family) : {d : Hand n // FullSidedWait d (n + 1)} :=
    ⟨familyHand n hn k, fullSidedWait_familyHand hn k⟩
  have hf : Function.Bijective f := by
    constructor
    · intro first second he
      exact familyHand_injective hn (congrArg Subtype.val he)
    · intro d
      obtain ⟨family, he⟩ := (fullSidedWait_n_plus_one_iff hn).mp d.property
      exact ⟨family, Subtype.ext he.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, card_family]

/-- There are exactly six full-sided waits with three ranks and two melds. -/
public theorem card_fullSidedWait_order_one :
    Nat.card {d : Hand 1 // FullSidedWait d 2} = 6 := by
  let f (a : Rank 1 × Bool) : {d : Hand 1 // FullSidedWait d 2} :=
    ⟨orderOneWait a.1 a.2, fullSidedWait_orderOneWait a.1 a.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      exact orderOneWait_injective (congrArg Subtype.val he)
    · intro d
      obtain ⟨a, b, hab⟩ := fullSidedWait_order_one_iff.mp d.property
      exact ⟨(a, b), Subtype.ext hab.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
  decide

end Ninegates
