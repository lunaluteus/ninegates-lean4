/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Interior and boundary ranks

Rank classes have equal cardinality, but the first and last ranks belong to different classes.
The hand consisting of one tile at each interior rank provides a common lower bound for the
class-size estimates in *Beyond Nine Gates*.
-/

namespace Ninegates

open scoped BigOperators

variable {n : ℕ}

/-- An interior rank is strictly between the first and last ranks. -/
@[expose] public def Rank.IsInterior (i : Rank n) : Prop :=
  0 < i.val ∧ i.val + 1 < 3 * n

/-- A boundary rank is the first or last rank. -/
@[expose] public def Rank.IsBoundary (i : Rank n) : Prop :=
  i.val = 0 ∨ i.val + 1 = 3 * n

/-- Class (0) and class (1) each contain a boundary rank. -/
@[expose] public def IsBoundaryClass (r : Fin 3) : Prop :=
  r ≠ 2

/-- Class (2) has only interior ranks. -/
@[expose] public def IsInteriorClass (r : Fin 3) : Prop :=
  r = 2

public theorem Rank.not_isInterior_iff_isBoundary (i : Rank n) :
    ¬i.IsInterior ↔ i.IsBoundary := by
  have := i.isLt
  unfold Rank.IsInterior Rank.IsBoundary
  omega

/-- The (k)-th rank of class (r), with the position (k) counted from zero. -/
@[expose] public def Rank.ofClass (r : Fin 3) (k : Fin n) : Rank n :=
  ⟨3 * k.val + ((r.val + 2) % 3), by have := k.isLt; omega⟩

@[simp] public theorem Rank.residue_ofClass (r : Fin 3) (k : Fin n) :
    (Rank.ofClass r k).residue = r := by
  apply Fin.ext
  have := r.isLt
  simp only [Rank.residue, Rank.number, Rank.ofClass]
  omega

public theorem Rank.ofClass_div (i : Rank n) :
    Rank.ofClass i.residue (⟨i.val / 3, by have := i.isLt; omega⟩ : Fin n) = i := by
  apply Fin.ext
  simp only [Rank.ofClass, Rank.residue, Rank.number]
  omega

public theorem Rank.ofClass_injective (r : Fin 3) :
    Function.Injective (Rank.ofClass (n := n) r) := by
  intro a b h
  apply Fin.ext
  have h' := congrArg Fin.val h
  simp only [Rank.ofClass] at h'
  omega

/-- The rank at each boundary belongs to its corresponding boundary class. -/
public theorem Rank.exists_boundary_residue (hn : 0 < n) {r : Fin 3}
    (hr : IsBoundaryClass r) : ∃ i : Rank n, i.IsBoundary ∧ i.residue = r := by
  have hlt := r.isLt
  have hr' : r.val ≠ 2 := fun h ↦ hr (Fin.ext h)
  by_cases h0 : r = 0
  · subst r
    exact ⟨⟨3 * n - 1, by omega⟩, Or.inr (by dsimp; omega), Fin.ext (by
      simp only [Rank.residue, Rank.number, Fin.val_zero]
      omega)⟩
  · have h1 : r = 1 := Fin.ext (by
      have : r.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      omega)
    subst r
    exact ⟨⟨0, by omega⟩, Or.inl rfl, Fin.ext rfl⟩

public theorem Rank.boundary_eq_of_residue_eq {i j : Rank n}
    (hi : i.IsBoundary) (hj : j.IsBoundary) (hr : i.residue = j.residue) : i = j := by
  apply Fin.ext
  have := i.isLt
  have hr' : (i.val + 1) % 3 = (j.val + 1) % 3 := congrArg Fin.val hr
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> omega

public theorem Rank.isInterior_of_residue_two {i : Rank n} (hi : IsInteriorClass i.residue) :
    i.IsInterior := by
  have hi' : (i.val + 1) % 3 = 2 := congrArg Fin.val hi
  have := i.isLt
  exact ⟨by omega, by omega⟩

/-- An interior rank of a boundary class lies at least two ranks away from either endpoint. -/
public theorem Rank.two_le_of_interior_boundaryClass {i : Rank n} (hi : i.IsInterior)
    (hr : IsBoundaryClass i.residue) : 2 ≤ i.val ∧ i.val + 2 < 3 * n := by
  have hr' : (i.val + 1) % 3 ≠ 2 := fun h ↦ hr (Fin.ext h)
  rcases hi with ⟨_, _⟩
  omega

/-- Within distance two on each side of a rank, every other residue class occurs. -/
public theorem Rank.exists_residue_on_both_sides {i : Rank n}
    (hi : 2 ≤ i.val) (hi' : i.val + 2 < 3 * n) {r : Fin 3} (hr : r ≠ i.residue) :
    ∃ a b : Rank n, a < i ∧ i < b ∧ a.residue = r ∧ b.residue = r := by
  have hn := i.isLt
  have hlt := r.isLt
  have hr' : r.val ≠ (i.val + 1) % 3 := fun h ↦ hr (Fin.ext h)
  refine ⟨⟨if i.val % 3 = r.val then i.val - 1 else i.val - 2, by split <;> omega⟩,
    ⟨if (i.val + 2) % 3 = r.val then i.val + 1 else i.val + 2, by split <;> omega⟩,
    ?_, ?_, Fin.ext ?_, Fin.ext ?_⟩
  · simp only [Fin.lt_def]
    split <;> omega
  · simp only [Fin.lt_def]
    split <;> omega
  · simp only [Rank.residue, Rank.number]
    split <;> omega
  · simp only [Rank.residue, Rank.number]
    split <;> omega

/-- The hand with one tile at each interior rank and none at the boundaries. -/
@[expose] public def interiorFloor (n : ℕ) : Hand n :=
  fun i ↦ if i.val = 0 ∨ i.val + 1 = 3 * n then 0 else 1

@[simp] public theorem interiorFloor_boundary {i : Rank n} (hi : i.IsBoundary) :
    interiorFloor n i = 0 :=
  ite_eq_left hi

@[simp] public theorem interiorFloor_interior {i : Rank n} (hi : i.IsInterior) :
    interiorFloor n i = 1 := by
  apply ite_eq_right
  rcases hi with ⟨_, _⟩
  omega

public theorem interiorFloor_nonneg (i : Rank n) : 0 ≤ interiorFloor n i := by
  unfold interiorFloor
  split <;> omega

public theorem interiorFloor_le_one (i : Rank n) : interiorFloor n i ≤ 1 := by
  unfold interiorFloor
  split <;> omega

public theorem interiorFloor_le {c : Hand n} (hc : 0 ≤ c)
    (hi : ∀ i : Rank n, i.IsInterior → 1 ≤ c i) : interiorFloor n ≤ c := by
  intro i
  by_cases h : i.IsInterior
  · rw [interiorFloor_interior h]
    exact hi i h
  · rw [interiorFloor_boundary ((i.not_isInterior_iff_isBoundary).mp h)]
    exact hc i

/-- Compute a class size by indexing its ranks in increasing order. -/
public theorem Hand.classSize_eq_sum_ofClass (c : Hand n) (r : Fin 3) :
    c.classSize r = ∑ k : Fin n, c (Rank.ofClass r k) := by
  symm
  unfold Hand.classSize
  refine Finset.sum_bij (fun k _ ↦ Rank.ofClass r k) (by simp)
    (fun _ _ _ _ h ↦ Rank.ofClass_injective r h) ?_ (by simp)
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  refine ⟨⟨i.val / 3, by have := i.isLt; omega⟩, Finset.mem_univ _, ?_⟩
  rw [← hi', Rank.ofClass_div]

/-- Each boundary class loses one tile from the all-ones floor. -/
public theorem interiorFloor_classSize (hn : 0 < n) (r : Fin 3) :
    (interiorFloor n).classSize r = (n : ℤ) - if r = 2 then 0 else 1 := by
  rw [Hand.classSize_eq_sum_ofClass]
  by_cases hr : r = 2
  · subst r
    have h k : interiorFloor n (Rank.ofClass 2 k) = 1 :=
      interiorFloor_interior (Rank.isInterior_of_residue_two (by simp [IsInteriorClass]))
    simp [h]
  · obtain ⟨b, hb, hbr⟩ := Rank.exists_boundary_residue hn hr
    let k₀ : Fin n := ⟨b.val / 3, by have := b.isLt; omega⟩
    have hbk : Rank.ofClass r k₀ = b := hbr ▸ Rank.ofClass_div b
    have h (k : Fin n) :
        interiorFloor n (Rank.ofClass r k) = 1 - if k = k₀ then 1 else 0 := by
      by_cases hk : k = k₀
      · simp [hk, hbk, hb]
      · have hi : (Rank.ofClass r k).IsInterior := by
          by_contra hni
          have he := Rank.boundary_eq_of_residue_eq
            ((Rank.not_isInterior_iff_isBoundary _).1 hni) hb (by simp [hbr])
          exact hk (Rank.ofClass_injective r (he.trans hbk.symm))
        simp [hk, hi]
    simp [h, hr, Finset.sum_sub_distrib, Finset.sum_ite_eq']

public theorem Hand.classSize_mono {c d : Hand n} (h : c ≤ d) (r : Fin 3) :
    c.classSize r ≤ d.classSize r :=
  Finset.sum_le_sum fun i _ ↦ h i

/-- The excess at selected ranks is bounded by the total excess in their class. -/
public theorem sum_sub_interiorFloor_le {c : Hand n} (hc : interiorFloor n ≤ c)
    {r : Fin 3} {s : Finset (Rank n)} (hs : ∀ i ∈ s, i.residue = r) :
    ∑ i ∈ s, (c i - interiorFloor n i) ≤ c.classSize r - (interiorFloor n).classSize r := by
  rw [← Hand.classSize_sub]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs i hi⟩)
    (fun i _ _ ↦ sub_nonneg.mpr (hc i))

public theorem sub_interiorFloor_le_classSize {c : Hand n} (hc : interiorFloor n ≤ c)
    (i : Rank n) :
    c i - interiorFloor n i ≤ c.classSize i.residue - (interiorFloor n).classSize i.residue := by
  simpa using sum_sub_interiorFloor_le hc (s := {i}) (by simp)

public theorem add_sub_interiorFloor_le_classSize {c : Hand n} (hc : interiorFloor n ≤ c)
    {i j : Rank n} (hij : i ≠ j) (hr : j.residue = i.residue) :
    c i - interiorFloor n i + (c j - interiorFloor n j) ≤
      c.classSize i.residue - (interiorFloor n).classSize i.residue := by
  have h := sum_sub_interiorFloor_le hc (s := {i, j}) (r := i.residue) (by
    simpa using hr)
  simp only [Finset.sum_insert, Finset.mem_singleton, hij, not_false_eq_true,
    Finset.sum_singleton] at h
  exact h

end Ninegates
