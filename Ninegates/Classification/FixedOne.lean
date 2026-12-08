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
import Mathlib.Tactic.SplitIfs

/-!
# Classification with fixed class 1

The first two ranks force an extra sequence outside the rows required by the two moving
tiles. The rows must then coincide, which leaves only the two fixed-class-1 families of
*Beyond Nine Gates*.
-/

namespace Ninegates

open scoped BigOperators

variable {n : ℕ} {c : Hand n}

private theorem sequenceHand_first_two (hn : 2 ≤ n) (σ : SeqStart n → ℤ) :
    sequenceHand σ ⟨0, by omega⟩ = σ ⟨0, by omega⟩ ∧
      sequenceHand σ ⟨1, by omega⟩ = σ ⟨0, by omega⟩ + σ ⟨1, by omega⟩ := by
  have h0 : seqAt σ 1 = σ ⟨0, by omega⟩ := seqAt_start σ ⟨0, by omega⟩
  have h1 : seqAt σ 2 = σ ⟨1, by omega⟩ := seqAt_start σ ⟨1, by omega⟩
  constructor
  · rw [sequenceHand_apply]
    change seqAt σ 1 + seqAt σ 0 + seqAt σ 0 = _
    simp [h0]
  · rw [sequenceHand_apply]
    change seqAt σ 2 + seqAt σ 1 + seqAt σ 0 = _
    rw [h0, h1, seqAt_zero, add_zero, add_comm]

private theorem first_pos_of_second_pillar (hn : 2 ≤ n) (h : FullSidedWait c (n + 1))
    (hs : c.fixedClass = 1) {p q : Rank n} (hpq : Pillars c 0 2 p q)
    (hq : q.number = 2) :
    1 ≤ c ⟨0, by omega⟩ := by
  let a : Rank n := ⟨0, by omega⟩
  let b : Rank n := ⟨1, by omega⟩
  have hbq : b = q := Rank.number_injective (by simpa [b, Rank.number] using hq.symm)
  have har : a.residue = 1 := rfl
  have hbr : b.residue = 2 := rfl
  have hap : a ≠ p := fun e ↦ by simp [e, hpq.p_residue] at har
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have haq : a ≠ q := fun e ↦ hab (e.trans hbq.symm)
  have hbp : b ≠ p := fun e ↦ by simp [e, hpq.p_residue] at hbr
  have hcb : c b = 3 := by
    have hle := sub_interiorFloor_le_classSize h.interiorFloor_le b
    have hc := (h.classSizes_n_plus_one hn).2 2 (by simp [hs])
    rw [hbr, hc, interiorFloor_classSize (by omega),
      interiorFloor_interior (Rank.isInterior_of_residue_two hbr)] at hle
    have hge : 3 ≤ c b := hbq ▸ hpq.q_ge
    simp at hle
    omega
  change 1 ≤ c a
  by_contra! hca
  have hca' : c a = 0 := by
    have hh : 0 ≤ c a := h.nonneg a
    exact (by omega : c a = 0)
  obtain ⟨j, hj, τ, hτ, hrem⟩ := hpq.fixed_draw h a (har.trans hs.symm)
  have hbj : b ≠ j := fun e ↦ by simp [e, hj, hs] at hbr
  have hval : sequenceHand τ b = 0 := by
    rw [hrem]
    simp only [Pi.sub_apply, Pi.add_apply, Hand.tile_apply, Hand.pair_apply,
      Hand.triplet_apply, hcb, hbj, hbp, hab.symm, ite_false, add_zero, sub_zero]
    rw [ite_eq_left hbq, sub_self]
  have hvala : sequenceHand τ a = 1 - if a = j then 2 else 0 := by
    rw [hrem]
    simp [hca', hap, haq]
  obtain ⟨hfa, hfb⟩ := sequenceHand_first_two hn τ
  have hu : 0 ≤ τ ⟨0, by omega⟩ := hτ _
  have hv : 0 ≤ τ ⟨1, by omega⟩ := hτ _
  change sequenceHand τ a = _ at hfa
  change sequenceHand τ b = _ at hfb
  rw [hvala] at hfa
  rw [hval] at hfb
  split at hfa <;> omega

private theorem starts_three_info {P : ℕ} {k : SeqStart n}
    (hk : k ∈ requiredStarts n 3 P (by decide) (by decide)) :
    3 ≤ k.val + 1 ∧ ((k.val + 1) % 3 = 0 ∨ (k.val + 1) % 3 = 1) := by
  obtain ⟨j, hj⟩ := (mem_requiredStarts_iff (by decide) (by decide)).mp hk
  split at hj <;> omega

private theorem starts_two_info {Q : ℕ} {k : SeqStart n}
    (hk : k ∈ requiredStarts n 2 Q (by decide) (by decide)) :
    2 ≤ k.val + 1 ∧ (Q ≠ 0 → 3 ≤ k.val + 1) ∧
      ((k.val + 1) % 3 = 0 ∨ (k.val + 1) % 3 = 2) := by
  obtain ⟨j, hj⟩ := (mem_requiredStarts_iff (by decide) (by decide)).mp hk
  split at hj <;> omega

private theorem fixedOne_placement_eq (hn : 2 ≤ n) {σ : SeqStart n → ℤ}
    (hσ : 0 ≤ σ) (hcount : ∑ k, σ k = n) {s : SeqStart n}
    (hs : s.val + 1 ≤ 2) (hsp : 1 ≤ σ s)
    (hA : ∀ k ∈ requiredStarts n 3 0 (by decide) (by decide), 1 ≤ σ k) :
    sequenceHand σ =
      Hand.rankInterval n 3 (3 * n - 3) + Hand.rankInterval n (s.val + 1) 3 := by
  let A := requiredStarts n 3 0 (by decide) (by decide)
  have hsA : s ∉ A := fun h ↦ by have := (starts_three_info h).1; omega
  have hcard : (insert s A).card = n := by
    rw [Finset.card_insert_of_notMem hsA]
    dsimp only [A]
    rw [card_requiredStarts]
    omega
  have hpositive : ∀ k ∈ insert s A, 1 ≤ σ k := by
    simp only [Finset.mem_insert]
    rintro k (rfl | hk)
    · exact hsp
    · exact hA k hk
  have hcoeff := coeff_eq_indicator_of_required_card hσ hpositive (by rw [hcount, hcard])
  have hinterval : (fun k => (if k ∈ insert s A then 1 else 0 : ℤ)) =
      intervalPlacement n 3 (n - 1) + intervalPlacement n (s.val + 1) 1 := by
    funext k
    have hA' : k ∈ A ↔ 3 ≤ k.val + 1 ∧ k.val + 1 < 3 + 3 * (n - 1) ∧
        (k.val + 1 - 3) % 3 = 0 := by
      dsimp only [A]
      rw [mem_requiredStarts_iff]
      constructor
      · rintro ⟨j, hj⟩
        have hjlt := j.isLt
        simp at hj
        omega
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨⟨(k.val + 1 - 3) / 3, by omega⟩, by simp; omega⟩
    have hs' : (s.val + 1 ≤ k.val + 1 ∧ k.val + 1 < s.val + 1 + 3 * 1 ∧
        (k.val + 1 - (s.val + 1)) % 3 = 0) ↔ k = s := by
      rw [Fin.ext_iff]
      omega
    rw [Pi.add_apply]
    simp only [intervalPlacement, ← hA', hs', Finset.mem_insert]
    by_cases hk : k = s <;> by_cases hkA : k ∈ A <;> simp [hk, hkA, hsA] at *
  rw [hcoeff, hinterval, sequenceHand_add,
    sequenceHand_intervalPlacement (by omega : 0 < 3) (by omega),
    sequenceHand_intervalPlacement (by omega : 0 < s.val + 1) (by omega)]
  congr 2
  omega

/-- A full-sided wait of meld count `n+1` and fixed class 1 belongs to family C or D. -/
public theorem fullSidedWait_fixedOne (hn : 2 ≤ n) (h : FullSidedWait c (n + 1))
    (hfix : c.fixedClass = 1) : ∃ b : Bool, c = classifyFamilyOne n hn b := by
  obtain ⟨p, q, hpq, hg⟩ := h.draw_pair_n_plus_one (x := 0) (y := 2) hn
    (by simp [hfix]) (by simp [hfix]) (by decide)
  obtain ⟨σ, hσ, hd, hnσ⟩ := hg.sequential
  have hpr : p.number % 3 = 0 := congrArg Fin.val hpq.p_residue
  have hqr : q.number % 3 = 2 := congrArg Fin.val hpq.q_residue
  obtain ⟨P, hP, hp⟩ := rank_number_as_class_index (a := 3) (by decide) (by decide) hpr
  obtain ⟨Q, hQ, hq⟩ := rank_number_as_class_index (a := 2) (by decide) (by decide) hqr
  let A := requiredStarts n 3 P (by decide) (by decide)
  let B := requiredStarts n 2 Q (by decide) (by decide)
  have hA : ∀ k ∈ A, 1 ≤ σ k := by
    intro k hk
    apply one_le_of_mem_requiredStarts hσ (by decide) (by decide) hp _ hk
    intro i hi
    rw [move, hd]
    exact hg.move_p i (hi.trans hpq.p_residue)
  have hB : ∀ k ∈ B, 1 ≤ σ k := by
    intro k hk
    apply one_le_of_mem_requiredStarts hσ (by decide) (by decide) hq _ hk
    intro i hi
    rw [move, hd]
    exact hg.move_q i (hi.trans hpq.q_residue)
  let a : Rank n := ⟨0, by omega⟩
  let b : Rank n := ⟨1, by omega⟩
  have hap : a ≠ p := fun e ↦ by simp [← e, a, Rank.number] at hpr
  have haq : a ≠ q := fun e ↦ by simp [← e, a, Rank.number] at hqr
  have hbp : b ≠ p := fun e ↦ by simp [← e, b, Rank.number] at hpr
  obtain ⟨hfa, hfb⟩ := sequenceHand_first_two hn σ
  change sequenceHand σ a = _ at hfa
  change sequenceHand σ b = _ at hfb
  -- A positive multiplicity at one of the first two ranks forces an extra start.
  obtain ⟨s, hs, hsp, hsQ⟩ : ∃ s : SeqStart n, s.val + 1 ≤ 2 ∧
      1 ≤ σ s ∧ (Q = 0 → s.val + 1 = 1) := by
    by_cases hQ0 : Q = 0
    · have hca : 1 ≤ c a := first_pos_of_second_pillar hn h hfix hpq (by omega)
      rw [hd] at hfa
      simp [hap, haq] at hfa
      exact ⟨⟨0, by omega⟩, by change 1 ≤ 2; decide, by omega, fun _ ↦ rfl⟩
    · have hcb := h.interior_positive (k := b) (by
        simp only [Rank.IsInterior, b]
        omega)
      have hbq : b ≠ q := fun e ↦ by
        have he := congrArg Rank.number e
        simp [b, Rank.number] at he
        simp [Rank.number] at hq
        omega
      rw [hd] at hfb
      simp [hbp, hbq] at hfb
      by_cases h0 : 1 ≤ σ ⟨0, by omega⟩
      · exact ⟨⟨0, by omega⟩, by change 1 ≤ 2; decide, h0, fun _ ↦ rfl⟩
      · exact ⟨⟨1, by omega⟩, by change 2 ≤ 2; decide, by omega, fun he ↦ (hQ0 he).elim⟩
  have hsA : s ∉ A := fun hk ↦ by have := (starts_three_info hk).1; omega
  have hsB : s ∉ B := by
    intro hk
    obtain ⟨h₁, h₂, _⟩ := starts_two_info hk
    by_cases he : Q = 0
    · have := hsQ he
      omega
    · have := h₂ he
      omega
  -- Each row uses all but one of the available sequences, so the rows coincide.
  have hsub : A ⊆ B := by
    intro k hk
    by_contra hne
    have he := atMostOne_outside hσ hnσ (card_requiredStarts (by decide) (by decide))
      hB (by omega) hsB hne hsp (hA k hk)
    exact hsA (he ▸ hk)
  have hAB : A = B := Finset.eq_of_subset_of_card_le hsub (by simp [A, B])
  -- Only the starts divisible by three can occur in both rows.
  have hP0 : P = 0 := by
    by_contra hP0
    let k : Fin (n - 1) := ⟨0, by omega⟩
    let t := requiredStart n 3 P (by decide) (by decide) k
    have ht : t ∈ B := hsub (requiredStart_mem _ _ k)
    obtain ⟨_, _, htr⟩ := starts_two_info ht
    have htn : t.val + 1 = 4 := by
      rw [requiredStart_number]
      simp [k, Nat.pos_of_ne_zero hP0]
    omega
  have hQmax : Q = n - 1 := by
    by_contra hQmax
    let k : Fin (n - 1) := ⟨Q, by omega⟩
    let t := requiredStart n 2 Q (by decide) (by decide) k
    have ht : t ∈ A := hAB ▸ (requiredStart_mem (by decide) (by decide) k : t ∈ B)
    have htr := (starts_three_info ht).2
    have htn : t.val + 1 = 2 + 3 * Q := by
      rw [requiredStart_number]
      simp [k]
    omega
  have he := fixedOne_placement_eq hn hσ hnσ hs hsp (by simpa [A, hP0] using hA)
  have hep : p = ⟨2, by omega⟩ := Rank.number_injective (by
    change p.number = 3
    omega)
  have heq : q = ⟨3 * n - 2, by omega⟩ := Rank.number_injective (by
    change q.number = 3 * n - 2 + 1
    omega)
  have hc : c = sequenceHand σ + Hand.pair p + Hand.pair q := by
    rw [hd]
    abel
  by_cases hss : s.val + 1 = 1
  · exact ⟨false, by simp [hc, he, hep, heq, classifyFamilyOne, hss]⟩
  · have hss' : s.val + 1 = 2 := by omega
    exact ⟨true, by simp [hc, he, hep, heq, classifyFamilyOne, hss']⟩

end Ninegates
