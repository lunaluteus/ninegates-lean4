/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Reverse
public import Ninegates.Scan
import Mathlib.Tactic.FinCases

/-!
# Congruence classes of draws and pairs

The rank sum gives an involution on the three residue classes. It fixes one
class and exchanges the other two, as in *Beyond Nine Gates* (arXiv:2611.06944).
-/

namespace Ninegates

variable {n m : ℕ} {c : Hand n} {i j : Rank n}

namespace Hand

/-- The fixed class of a hand is its rank sum modulo three. -/
@[expose] public def fixedClass (c : Hand n) : Fin 3 :=
  ⟨(c.rankSum % 3).toNat, by omega⟩

public theorem fixedClass_val (c : Hand n) :
    (c.fixedClass.val : ℤ) = c.rankSum % 3 := by
  change ((c.rankSum % 3).toNat : ℤ) = c.rankSum % 3
  omega

/-- For a draw in class `r`, the winning pair must belong to this class. -/
@[expose] public def partnerClass (c : Hand n) (r : Fin 3) : Fin 3 :=
  ⟨(6 - c.fixedClass.val - r.val) % 3, Nat.mod_lt _ (by decide)⟩

public theorem partnerClass_involutive (c : Hand n) : Function.Involutive c.partnerClass := by
  intro r
  apply Fin.ext
  have hs := c.fixedClass.isLt
  have hr := r.isLt
  simp only [partnerClass]
  omega

public theorem partnerClass_eq_self_iff (c : Hand n) (r : Fin 3) :
    c.partnerClass r = r ↔ r = c.fixedClass := by
  have hs := c.fixedClass.isLt
  have hr := r.isLt
  simp only [Fin.ext_iff, partnerClass]
  omega

/-- The partner of either interchanging class is the other interchanging class. -/
public theorem partnerClass_eq (c : Hand n) {x y : Fin 3} (hx : x ≠ c.fixedClass)
    (hy : y ≠ c.fixedClass) (hxy : x ≠ y) : c.partnerClass x = y := by
  have hs := c.fixedClass.isLt
  have hxl := x.isLt
  have hyl := y.isLt
  simp only [Fin.ext_iff, partnerClass] at *
  omega

public theorem fixedClass_reverse (c : Hand n) (hsize : c.size % 3 = 1) :
    c.reverse.fixedClass.val = (4 - c.fixedClass.val) % 3 := by
  have h := c.reverse.fixedClass_val
  rw [rankSum_reverse] at h
  have he : (3 * (n : ℤ) + 1) * c.size = 3 * ((n : ℤ) * c.size) + c.size := by
    simp only [Int.add_mul, Int.mul_assoc, one_mul]
  rw [he] at h
  have hs := c.fixedClass_val
  have hslt := c.fixedClass.isLt
  omega

/-- An interchanging class contains one fewer tile modulo three than the fixed class. -/
public theorem classSize_modEq (c : Hand n) (hsize : c.size % 3 = 1)
    {r : Fin 3} (hr : r ≠ c.fixedClass) :
    (c.classSize r + 1) % 3 = c.classSize c.fixedClass % 3 := by
  have hn := c.order_pos_of_size_ne_zero (by omega)
  obtain ⟨i, hi⟩ := Rank.residue_surjective hn c.fixedClass
  have hs := c.fixedClass_val
  have him : (i.number : ℤ) % 3 = c.rankSum % 3 := by
    have h := congrArg Fin.val hi
    simp only [Rank.residue] at h
    omega
  have h := (c - tile i).classSize_modEq_iff.mpr ⟨by simp only [size_sub, size_tile]; omega,
    by simp only [rankSum_sub, rankSum_tile]; omega⟩
  have hc : ∀ a b : Fin 3, (c - tile i).classSize a % 3 = (c - tile i).classSize b % 3 := by
    intro a b
    rcases h with ⟨h₁, h₂⟩
    unfold Int.ModEq at h₁ h₂
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact h₁ | exact h₂ | exact h₁.symm | exact h₂.symm |
        exact h₁.trans h₂ | exact h₂.symm.trans h₁.symm
  have he := hc r c.fixedClass
  simp only [classSize_sub, classSize_tile, hi, Ne.symm hr, ite_false, sub_zero, ite_true] at he
  omega

end Hand

/-- The draw rank and the pair rank add to the negative rank sum modulo three. -/
public theorem DrawPair.rankSum_mod (h : DrawPair c i j) :
    (c.rankSum + i.number + j.number) % 3 = 0 := by
  have hm := Meldable.rankSum_mod h
  simp only [Hand.rankSum_sub, Hand.rankSum_add, Hand.rankSum_tile, Hand.rankSum_pair] at hm
  omega

/-- The residue of a winning pair is determined by the residue of the draw. -/
public theorem DrawPair.residue_eq (h : DrawPair c i j) :
    j.residue = c.partnerClass i.residue := by
  have hm := h.rankSum_mod
  have hs := c.fixedClass_val
  have hslt := c.fixedClass.isLt
  apply Fin.ext
  simp only [Hand.partnerClass, Rank.residue]
  omega

public theorem FullSidedWait.classSize_modEq (h : FullSidedWait c m)
    {r : Fin 3} (hr : r ≠ c.fixedClass) :
    (c.classSize r + 1) % 3 = c.classSize c.fixedClass % 3 :=
  c.classSize_modEq (by rw [h.size_eq]; omega) hr

end Ninegates
