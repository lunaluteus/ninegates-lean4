/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Classification.Families
public import Ninegates.Classification.RequiredStarts
public import Ninegates.Classification.Structure
import Mathlib.Tactic.Abel

/-!
# Classification in fixed class two

The two interchanging pair ranks force sequences in their common remainder.
The cardinality of the forced starts determines both pair ranks and the hand
as in the fixed class 2 case of *Beyond Nine Gates* (arXiv:2611.06944).
-/

namespace Ninegates

variable {n : ℕ} {c : Hand n}

private theorem fixedTwo_pair_bounds (hn : 2 ≤ n) {P Q : ℕ} (hP : P < n) (hQ : Q < n)
    {σ : SeqStart n → ℤ} (hσ : 0 ≤ σ) (hc : ∑ k, σ k = n)
    (hPσ : ∀ k ∈ requiredStarts n 1 P (by decide) (by decide), 1 ≤ σ k)
    (hQσ : ∀ k ∈ requiredStarts n 3 Q (by decide) (by decide), 1 ≤ σ k) :
    P ≤ 1 ∧ n - 2 ≤ Q := by
  let A := requiredStarts n 1 P (by decide) (by decide)
  let B := requiredStarts n 3 Q (by decide) (by decide)
  constructor
  -- Two leftward shifts from the first class would add two starts absent from the other list.
  · by_contra h
    let s : Fin (n - 1) := ⟨0, by omega⟩
    let t : Fin (n - 1) := ⟨1, by omega⟩
    let a := requiredStart n 1 P (by decide) (by decide) s
    let b := requiredStart n 1 P (by decide) (by decide) t
    have han : a.val + 1 = 2 := by
      rw [requiredStart_number]
      simp only [s]
      rw [ite_eq_left (by omega : 0 < P)]
    have hbn : b.val + 1 = 5 := by
      rw [requiredStart_number]
      simp only [t]
      rw [ite_eq_left (by omega : 1 < P)]
    have haB {v : SeqStart n} (hv : (v.val + 1) % 3 = 2) : v ∉ B := by
      intro hm
      obtain ⟨k, hk⟩ := (mem_requiredStarts_iff (by decide) (by decide)).mp hm
      split at hk <;> omega
    have hab := atMostOne_outside hσ hc (card_requiredStarts (n := n) (u := Q) (a := 3)
      (by decide) (by decide)) hQσ (by omega) (haB (by omega : (a.val + 1) % 3 = 2))
      (haB (by omega : (b.val + 1) % 3 = 2))
      (hPσ _ (requiredStart_mem _ _ s)) (hPσ _ (requiredStart_mem _ _ t))
    have he := congrArg Fin.val hab
    omega
  -- Two rightward shifts from the second class give the symmetric obstruction.
  · by_contra h
    let s : Fin (n - 1) := ⟨Q, by omega⟩
    let t : Fin (n - 1) := ⟨Q + 1, by omega⟩
    let a := requiredStart n 3 Q (by decide) (by decide) s
    let b := requiredStart n 3 Q (by decide) (by decide) t
    have han : a.val + 1 = 3 + 3 * Q := by
      rw [requiredStart_number]
      simp [s]
    have hbn : b.val + 1 = 3 + 3 * (Q + 1) := by
      rw [requiredStart_number]
      simp [t]
    have haA {v : SeqStart n} (hv : (v.val + 1) % 3 = 0) : v ∉ A := by
      intro hm
      obtain ⟨k, hk⟩ := (mem_requiredStarts_iff (by decide) (by decide)).mp hm
      split at hk <;> omega
    have hab := atMostOne_outside hσ hc (card_requiredStarts (n := n) (u := P) (a := 1)
      (by decide) (by decide)) hPσ (by omega) (haA (by omega : (a.val + 1) % 3 = 0))
      (haA (by omega : (b.val + 1) % 3 = 0))
      (hQσ _ (requiredStart_mem _ _ s)) (hQσ _ (requiredStart_mem _ _ t))
    have he := congrArg Fin.val hab
    omega

private theorem first_required_not_fixedTwo_last (hn : 2 ≤ n) (P Q : ℕ) :
    requiredStart n 1 P (by decide) (by decide) ⟨0, by omega⟩ ∉
      requiredStarts n 3 Q (by decide) (by decide) := by
  intro hm
  obtain ⟨k, hk⟩ := (mem_requiredStarts_iff (by decide) (by decide)).mp hm
  rw [requiredStart_number] at hk
  simp only at hk
  split at hk <;> split at hk <;> omega

private theorem interior_two_tiles_move (hn : 2 ≤ n) {p q : Rank n}
    (hp : p.number % 3 = 1) (hq : q.number % 3 = 0)
    (hpl : p.number ≤ 4) (hql : 3 * n - 3 ≤ q.number) :
    let d := Hand.rankInterval n 2 (3 * n - 2) + Hand.tile p + Hand.tile q
    SequentiallyMeldable d ∧
      (∀ i : Rank n, i.residue = p.residue → SequentiallyMeldable (move d p i)) ∧
      (∀ i : Rank n, i.residue = q.residue → SequentiallyMeldable (move d q i)) := by
  dsimp only
  have hqn := q.number_pos
  refine ⟨sequentiallyMeldable_interior_add_tiles hp hq hn (by omega), ?_, ?_⟩
  · intro i hi
    have him := congrArg Fin.val hi
    simp only [Rank.residue] at him
    have hil := i.number_le
    have hre : move (Hand.rankInterval n 2 (3 * n - 2) + Hand.tile p + Hand.tile q) p i =
        Hand.rankInterval n 2 (3 * n - 2) + Hand.tile i + Hand.tile q := by
      unfold move
      abel
    rw [hre]
    exact sequentiallyMeldable_interior_add_tiles (him.trans hp) hq hn (by omega)
  · intro i hi
    have him := congrArg Fin.val hi
    simp only [Rank.residue] at him
    have hil := i.number_pos
    simp only [move, add_sub_cancel_right]
    exact sequentiallyMeldable_interior_add_tiles hp (him.trans hq) hn (by omega)

/-- A full-sided wait with fixed class 2 has a classified family representative. -/
public theorem fullSidedWait_fixedTwo (hn : 2 ≤ n) (h : FullSidedWait c (n + 1))
    (hfix : c.fixedClass = 2) : ∃ f, c = familyHand n hn f := by
  obtain ⟨p, q, hpq, hg⟩ := h.draw_pair_n_plus_one (x := 1) (y := 0) hn
    (by simp [hfix]) (by simp [hfix]) (by decide)
  obtain ⟨σ, hσ, hd, hnσ⟩ := hg.sequential
  have hpr := congrArg Fin.val hpq.p_residue
  have hqr := congrArg Fin.val hpq.q_residue
  simp only [Rank.residue, Fin.val_one, Fin.val_zero] at hpr hqr
  obtain ⟨P, hP, hp⟩ := rank_number_as_class_index (a := 1) (by decide) (by decide) hpr
  obtain ⟨Q, hQ, hq⟩ := rank_number_as_class_index (a := 3) (by decide) (by decide) hqr
  let A := requiredStarts n 1 P (by decide) (by decide)
  let B := requiredStarts n 3 Q (by decide) (by decide)
  have hMP (i : Rank n) (hi : i.residue = p.residue) :
      SequentiallyMeldable (move (sequenceHand σ) p i) := by
    rw [move, hd]
    exact hg.move_p i (hi.trans hpq.p_residue)
  have hMQ (i : Rank n) (hi : i.residue = q.residue) :
      SequentiallyMeldable (move (sequenceHand σ) q i) := by
    rw [move, hd]
    exact hg.move_q i (hi.trans hpq.q_residue)
  have hA : ∀ k ∈ A, 1 ≤ σ k :=
    fun _ hk => one_le_of_mem_requiredStarts hσ (by decide) (by decide) hp hMP hk
  have hB : ∀ k ∈ B, 1 ≤ σ k :=
    fun _ hk => one_le_of_mem_requiredStarts hσ (by decide) (by decide) hq hMQ hk
  -- The two sets of required starts restrict the two pair ranks to the ends of their classes.
  obtain ⟨hPl, hQl⟩ := fixedTwo_pair_bounds hn hP hQ hσ hnσ hA hB
  have hposs : p.number = 1 ∨ p.number = 4 := by omega
  have hqoss : q.number = 3 * n - 3 ∨ q.number = 3 * n := by omega
  obtain ⟨hD, hDP, hDQ⟩ := interior_two_tiles_move hn hpr hqr (by omega) (by omega)
  obtain ⟨τ, hτ, he⟩ := hD
  have he' : classifyFamilyTwo p q - Hand.pair p - Hand.pair q =
      Hand.rankInterval n 2 (3 * n - 2) + Hand.tile p + Hand.tile q := by
    simp only [classifyFamilyTwo, Hand.pair, Hand.triplet, two_nsmul, three_nsmul]
    abel
  have hτrem := he.trans he'.symm
  have hsum := (fullSidedWait_classifyFamilyTwo hn hposs hqoss).size_eq
  have hnτ : ∑ k, τ k = (n : ℤ) := by
    have hsize := congrArg Hand.size hτrem
    rw [Hand.size_sub, Hand.size_sub, Hand.size_pair, Hand.size_pair, hsum,
      sequenceHand_size] at hsize
    omega
  have hB' : ∀ k ∈ B, 1 ≤ τ k := by
    intro k hk
    apply one_le_of_mem_requiredStarts hτ (by decide) (by decide) hq _ hk
    intro i hi
    rw [he]
    exact hDQ i hi
  let s := requiredStart n 1 P (by decide) (by decide) ⟨0, by omega⟩
  have hsB : s ∉ B := first_required_not_fixedTwo_last hn P Q
  have hsA : s ∈ A := requiredStart_mem _ _ _
  have hsτ : 1 ≤ τ s := by
    apply one_le_of_mem_requiredStarts hτ (by decide) (by decide) hp _ hsA
    intro i hi
    rw [he]
    exact hDP i hi
  have hcard : (insert s B).card = n := by
    simp only [Finset.card_insert_of_notMem hsB, B, card_requiredStarts]
    omega
  -- Both placements have exactly one copy of each of these n starts.
  have hEq := coeffs_eq_of_required hσ hτ
    (S := insert s B) (fun k hk => by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hA s hsA
      · exact hB k hk)
    (fun k hk => by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hsτ
      · exact hB' k hk)
    hcard hnσ hnτ
  rw [hEq, hτrem] at hd
  obtain ⟨f, hf⟩ := exists_familyHand_eq_classifyFamilyTwo hn hposs hqoss
  refine ⟨f, ?_⟩
  rw [hf]
  calc
    c = (c - Hand.pair p - Hand.pair q) + Hand.pair p + Hand.pair q := by abel
    _ = _ := by rw [← hd]; abel

end Ninegates
