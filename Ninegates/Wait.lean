/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Meld
import Mathlib.Tactic.Abel

/-!
# Full-sided waits

A draw wins using a specified pair when removing the pair from the completed
hand leaves a meldable hand. This is the winning condition and draw-pair
relation of *Beyond Nine Gates* (arXiv:2611.06944).
-/

namespace Ninegates

variable {n m : ℕ} {c : Hand n} {i j : Rank n}

/-- Drawing rank `i` admits a winning decomposition with a pair at rank `j`. -/
@[expose] public def DrawPair (c : Hand n) (i j : Rank n) : Prop :=
  Meldable (c + Hand.tile i - Hand.pair j)

/-- Adding a meldable hand preserves a winning draw and pair. -/
public theorem DrawPair.add_meldable {c d : Hand n} {i j : Rank n}
    (h : DrawPair c i j) (hd : Meldable d) : DrawPair (c + d) i j := by
  unfold DrawPair at h ⊢
  convert h.add hd using 1
  abel

/-- A nonnegative hand of size `3 * m + 1` that wins on every draw. -/
public structure FullSidedWait (c : Hand n) (m : ℕ) : Prop where
  /-- Each rank has nonnegative multiplicity. -/
  nonneg : 0 ≤ c
  /-- The number of tiles before drawing. -/
  size_eq : c.size = 3 * (m : ℤ) + 1
  /-- Every draw admits a winning pair. -/
  draw : ∀ i, ∃ j, DrawPair c i j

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

/-- A full-sided wait is live when every completed hand respects the four-copy bound. -/
@[expose] public def LiveFullSidedWait (c : Hand n) (m : ℕ) : Prop :=
  FullSidedWait c m ∧ ∀ i j : Rank n, (c + Hand.tile i) j ≤ 4

/-- Liveness amounts to having at most three tiles of each rank before drawing. -/
public theorem liveFullSidedWait_iff :
    LiveFullSidedWait c m ↔ FullSidedWait c m ∧ ∀ i, c i ≤ 3 := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h i
    have hi := h i i
    simp only [Pi.add_apply, Hand.tile_apply, ite_true] at hi
    omega
  · intro h i j
    have hj := h j
    simp only [Pi.add_apply, Hand.tile_apply]
    split <;> omega

/-- If the drawn tile is elsewhere, the winning pair was already present in the hand. -/
public theorem DrawPair.two_le (h : DrawPair c i j) (hne : i ≠ j) : 2 ≤ c j := by
  have hj := Meldable.nonneg h j
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Hand.tile_apply, Hand.pair_apply,
    Ne.symm hne, ite_false, ite_true, add_zero] at hj
  omega

end Ninegates
