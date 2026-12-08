/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Classification.Main
public import Ninegates.Minimal
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counts of minimal waits at the standard meld count

The standard Mahjong example in *Beyond Nine Gates* follows from the classification
and minimality at the least possible meld count.
-/

namespace Ninegates

variable {n m : ℕ}

/-- Below the standard meld count there are no minimal full-sided waits. -/
public theorem not_minimalFullSidedWait_of_le {c : Hand n} (hn : 0 < n) (hm : m ≤ n) :
    ¬ MinimalFullSidedWait c m :=
  fun h ↦ not_fullSidedWait_of_le hn hm h.wait

/-- The type of minimal full-sided waits below the standard meld count is empty. -/
public theorem isEmpty_minimalFullSidedWait_of_le (hn : 0 < n) (hm : m ≤ n) :
    IsEmpty {c : Hand n // MinimalFullSidedWait c m} :=
  ⟨fun h ↦ not_minimalFullSidedWait_of_le hn hm h.property⟩

/-- Below the standard meld count the number of minimal full-sided waits is zero. -/
public theorem card_minimalFullSidedWait_of_le (hn : 0 < n) (hm : m ≤ n) :
    Nat.card {c : Hand n // MinimalFullSidedWait c m} = 0 := by
  let _ := isEmpty_minimalFullSidedWait_of_le hn hm
  exact Nat.card_of_isEmpty

private theorem card_minimal_eq_card_full (hn : 0 < n) :
    Nat.card {c : Hand n // MinimalFullSidedWait c (n + 1)} =
      Nat.card {c : Hand n // FullSidedWait c (n + 1)} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivProp
  funext c
  exact propext ⟨fun h ↦ h.wait, fun h ↦ h.minimal_n_plus_one hn⟩

/-- At the standard meld count, there are eight minimal waits in every order at least two. -/
public theorem card_minimalFullSidedWait_n_plus_one (hn : 2 ≤ n) :
    Nat.card {c : Hand n // MinimalFullSidedWait c (n + 1)} = 8 :=
  (card_minimal_eq_card_full (by omega)).trans (card_fullSidedWait_n_plus_one hn)

/-- In order one, there are six minimal waits at the standard meld count. -/
public theorem card_minimalFullSidedWait_order_one :
    Nat.card {c : Hand 1 // MinimalFullSidedWait c 2} = 6 :=
  (card_minimal_eq_card_full (by decide : 0 < 1)).trans card_fullSidedWait_order_one

end Ninegates
