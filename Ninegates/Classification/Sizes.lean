/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Classification.Interior
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Class sizes in a full-sided wait

We first bound each residue class using interior positivity and the possible winning pairs.
At meld count (n+1), the class-size congruences leave two cases. The missing-rank
restriction excludes the second case in orders at least two.
-/

namespace Ninegates

open scoped BigOperators

variable {n m : ℕ} {c : Hand n}

public theorem FullSidedWait.interiorFloor_le (h : FullSidedWait c m) : interiorFloor n ≤ c :=
  Ninegates.interiorFloor_le h.nonneg fun _ hi ↦ h.interior_positive hi

private theorem FullSidedWait.fixedClass_size_lower_bound (h : FullSidedWait c m) (hn : 0 < n) :
    (n : ℤ) ≤ c.classSize c.fixedClass := by
  have hf := h.interiorFloor_le
  have hfloor := interiorFloor_classSize hn c.fixedClass
  have hbound := Hand.classSize_mono hf c.fixedClass
  by_cases hr : c.fixedClass = 2
  · rw [hr] at hbound ⊢
    simp [hr] at hfloor
    omega
  · by_contra! hsmall
    have hbudget : c.classSize c.fixedClass - (interiorFloor n).classSize c.fixedClass = 0 := by
      simp only [hr, ite_false] at hfloor
      omega
    obtain ⟨i, hi, hr'⟩ := Rank.exists_boundary_residue hn hr
    obtain ⟨j, hj⟩ := h.draw i
    have hj' : j.residue = c.fixedClass := by
      rw [hj.residue_eq, hr', (c.partnerClass_eq_self_iff _).2 rfl]
    have hcj := sub_interiorFloor_le_classSize hf j
    rw [hj', hbudget] at hcj
    have hb := Meldable.nonneg hj j
    by_cases hij : i = j
    · subst j
      rw [interiorFloor_boundary hi] at hcj
      simp at hb
      omega
    · have hf' := interiorFloor_le_one j
      simp [Ne.symm hij] at hb
      omega

private theorem FullSidedWait.interchangingClass_size_lower_bound (h : FullSidedWait c m)
    (hn : 0 < n) {r : Fin 3} (hr : r ≠ c.fixedClass) : (n : ℤ) + 1 ≤ c.classSize r := by
  have hpartner : c.partnerClass r ≠ r := fun he ↦ hr ((c.partnerClass_eq_self_iff _).1 he)
  have hd {i : Rank n} (hi : i.residue = c.partnerClass r) :
      ∃ j, DrawPair c i j ∧ j.residue = r ∧ 2 ≤ c j := by
    obtain ⟨j, hj⟩ := h.draw i
    have he : j.residue = r := by rw [hj.residue_eq, hi, c.partnerClass_involutive r]
    exact ⟨j, hj, he, hj.two_le (fun h' ↦ hpartner (hi.symm.trans (h' ▸ he)))⟩
  obtain ⟨i, hi⟩ := Rank.residue_surjective hn (c.partnerClass r)
  obtain ⟨q, _, hqr, hq⟩ := hd hi
  have hf := h.interiorFloor_le
  have hq' := sub_interiorFloor_le_classSize hf q
  rw [hqr, interiorFloor_classSize hn] at hq'
  have hqf := interiorFloor_le_one q
  by_contra! hsmall
  have hb : IsBoundaryClass r := by
    intro hr'
    rw [hr'] at hsmall
    simp [hr'] at hq'
    omega
  rw [ite_eq_right hb] at hq'
  have hqi : q.IsInterior := by
    by_contra hni
    rw [interiorFloor_boundary ((q.not_isInterior_iff_isBoundary).1 hni)] at hq'
    omega
  have hqeq : c q = 2 := by omega
  have huniq {j : Rank n} (hj : j.residue = r) (hj' : 2 ≤ c j) : j = q := by
    by_contra hne
    have hsum := add_sub_interiorFloor_le_classSize hf hne (hqr.trans hj.symm)
    rw [hj, interiorFloor_classSize hn, ite_eq_right hb] at hsum
    have hf' := interiorFloor_le_one j
    omega
  obtain ⟨hl, hh⟩ := Rank.two_le_of_interior_boundaryClass hqi (by simpa [hqr] using hb)
  obtain ⟨a, b, ha, hbj, har, hbr⟩ :=
    Rank.exists_residue_on_both_sides hl hh (r := c.partnerClass r) (by simpa [hqr] using hpartner)
  obtain ⟨u, hau, hur, hu⟩ := hd har
  obtain ⟨v, hbv, hvr, hv⟩ := hd hbr
  have huq := huniq hur hu
  have hvq := huniq hvr hv
  subst u v
  have hthree := incoming_edges_both_sides ha hbj hau hbv
  omega

/-- The fixed class has at least (n) tiles and each interchanging class at least (n+1). -/
public theorem FullSidedWait.classSize_lower_bound (h : FullSidedWait c m) (hn : 0 < n)
    (r : Fin 3) : (n : ℤ) + (if r = c.fixedClass then 0 else 1) ≤ c.classSize r := by
  by_cases hr : r = c.fixedClass
  · simpa [hr] using h.fixedClass_size_lower_bound hn
  · simpa [hr] using h.interchangingClass_size_lower_bound hn hr

private theorem Fin.sum_three_perm {A : Type*} [AddCommMonoid A] (f : Fin 3 → A)
    {s x y : Fin 3} (hsx : s ≠ x) (hsy : s ≠ y) (hxy : x ≠ y) :
    ∑ r, f r = f s + f x + f y := by
  rw [Fin.sum_univ_three]
  fin_cases s <;> fin_cases x <;> fin_cases y <;>
    first | contradiction | ac_rfl

/-- The size of a hand is the sum of the three distinct class sizes, in any order. -/
public theorem Hand.size_eq_three_classSizes (c : Hand n) {s x y : Fin 3}
    (hsx : s ≠ x) (hsy : s ≠ y) (hxy : x ≠ y) :
    c.size = c.classSize s + c.classSize x + c.classSize y := by
  rw [← Fin.sum_three_perm (c.classSize) hsx hsy hxy, Fin.sum_univ_three]
  exact c.size_eq_classSize

/-- At least (n+1) melds are necessary for a full-sided wait of positive order. -/
public theorem not_fullSidedWait_of_le (hn : 0 < n) (hm : m ≤ n) : ¬ FullSidedWait c m := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x : Fin 3, x ≠ c.fixedClass := by
    by_cases h0 : c.fixedClass = 0
    · exact ⟨1, by simp [h0]⟩
    · exact ⟨0, Ne.symm h0⟩
  let y := c.partnerClass x
  have hxy : x ≠ y := fun e ↦ hx ((c.partnerClass_eq_self_iff x).1 e.symm)
  have hy : y ≠ c.fixedClass := by
    intro e
    have hf := c.partnerClass_involutive x
    rw [show c.partnerClass x = c.fixedClass from e,
      (c.partnerClass_eq_self_iff _).2 rfl] at hf
    exact hx hf.symm
  have hs := h.classSize_lower_bound hn c.fixedClass
  have hx' := h.classSize_lower_bound hn x
  have hy' := h.classSize_lower_bound hn y
  have hsize := h.size_eq
  rw [c.size_eq_three_classSizes hx.symm hy.symm hxy] at hsize
  simp [hx, hy] at hs hx' hy'
  omega

/-- The number of sequences is bounded by the size of every residue class. -/
public theorem MeldPlacement.sum_seq_le_classSize {p : MeldPlacement n}
    (hp : p.Nonneg) (r : Fin 3) : (∑ i, p.seq i) ≤ p.hand.classSize r := by
  have ht : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Rank n ↦ i.residue = r), p.trip i :=
    Finset.sum_nonneg fun i _ ↦ hp.2 i
  rw [p.classSize_hand]
  omega

/-- A larger class than the number of sequences must contain a triplet. -/
public theorem MeldPlacement.exists_triplet_of_lt_classSize {p : MeldPlacement n}
    {r : Fin 3} (hr : (∑ i, p.seq i) < p.hand.classSize r) :
    ∃ i, i.residue = r ∧ 0 < p.trip i := by
  by_contra! hn
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Rank n ↦ i.residue = r), p.trip i) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ hn i (Finset.mem_filter.mp hi).2
  rw [p.classSize_hand] at hr
  omega

/-- A represented triplet contributes at least three tiles at its rank. -/
public theorem MeldPlacement.three_le_of_trip {p : MeldPlacement n} {i : Rank n}
    (hp : p.Nonneg) (hi : 0 < p.trip i) : 3 ≤ p.hand i := by
  have hs := sequenceHand_nonneg hp.1 i
  simp [MeldPlacement.hand] at *
  omega

/-- The congruence conditions leave two possible class-size distributions at meld count (n+1). -/
public theorem FullSidedWait.classSizes_two_cases (h : FullSidedWait c (n + 1)) (hn : 0 < n)
    {x y : Fin 3} (hx : x ≠ c.fixedClass) (hy : y ≠ c.fixedClass) (hxy : x ≠ y) :
    (c.classSize c.fixedClass = n ∧ c.classSize x = (n : ℤ) + 2 ∧ c.classSize y = (n : ℤ) + 2) ∨
      (c.classSize c.fixedClass = (n : ℤ) + 2 ∧
        c.classSize x = (n : ℤ) + 1 ∧ c.classSize y = (n : ℤ) + 1) := by
  have hsize := h.size_eq
  rw [c.size_eq_three_classSizes hx.symm hy.symm hxy] at hsize
  have hs := h.classSize_lower_bound hn c.fixedClass
  have hx' := h.classSize_lower_bound hn x
  have hy' := h.classSize_lower_bound hn y
  have hxc := h.classSize_modEq hn hx
  have hyc := h.classSize_modEq hn hy
  simp [hx, hy] at hs hx' hy'
  omega

private theorem DrawPair.residues_of_nonfixed {i j : Rank n} (h : DrawPair c i j)
    (hi : i.residue ≠ c.fixedClass) : j.residue ≠ c.fixedClass ∧ i.residue ≠ j.residue := by
  constructor
  · intro hj
    apply hi
    apply (c.partnerClass_involutive).injective
    rw [← h.residue_eq, hj]
    exact (c.partnerClass_eq_self_iff _).2 rfl |>.symm
  · intro he
    exact hi ((c.partnerClass_eq_self_iff _).1 (h.residue_eq.symm.trans he.symm))

private theorem triplet_of_small_pair_class {i j : Rank n} {p : MeldPlacement n}
    (hp : p.Nonneg) (he : p.hand = c + Hand.tile i - Hand.pair j)
    (hij : i.residue ≠ j.residue) (hj : c.classSize j.residue = (n : ℤ) + 1)
    {r : Fin 3} (hr : p.hand.classSize r = (n : ℤ) + 2) :
    ∃ k, k.residue = r ∧ 0 < p.trip k := by
  have hb := p.sum_seq_le_classSize hp j.residue
  simp [he, hj, hij] at hb
  exact p.exists_triplet_of_lt_classSize (by omega : (∑ i, p.seq i) < p.hand.classSize r)

private theorem adjacent_missing_rank_conflict {d : Hand n} {k : Rank n} (hn : 2 ≤ n)
    (hk : d k = 0) (hkr : k.residue = 2)
    (hd : ∀ i : Rank n, i.residue ≠ 2 → ∃ j, DrawPair d i j) : False := by
  obtain ⟨hkl, hkh⟩ := Rank.isInterior_of_residue_two hkr
  let a : Rank n := ⟨k.val - 1, by omega⟩
  let b : Rank n := ⟨k.val + 1, hkh⟩
  have ha : a < k := by simp [a, Fin.lt_def]; omega
  have hb : k < b := by simp [b, Fin.lt_def]
  have hk' : (k.val + 1) % 3 = 2 := congrArg Fin.val hkr
  obtain ⟨u, hu⟩ := hd a (by simp [a, Fin.ext_iff, Rank.residue, Rank.number]; omega)
  obtain ⟨v, hv⟩ := hd b (by simp [b, Fin.ext_iff, Rank.residue, Rank.number]; omega)
  obtain ⟨_, _, hl, hr⟩ := waits_across_missing_rank hk ha hb hu hv
  by_cases hll : 2 ≤ k.val
  · let a' : Rank n := ⟨k.val - 2, by omega⟩
    have ha' : a' < k := by simp [a', Fin.lt_def]; omega
    obtain ⟨u', hu'⟩ := hd a' (by simp [a', Fin.ext_iff, Rank.residue, Rank.number]; omega)
    have h₁ := (hl ha hu).2.2
    have h₂ := (hl ha' hu').2.2
    simp [a, Rank.number] at h₁
    simp [a', Rank.number] at h₂
    omega
  · let b' : Rank n := ⟨k.val + 2, by omega⟩
    have hb' : k < b' := by simp [b', Fin.lt_def]
    obtain ⟨v', hv'⟩ := hd b' (by simp [b', Fin.ext_iff, Rank.residue, Rank.number]; omega)
    have h₁ := (hr hb hv).2.2
    have h₂ := (hr hb' hv').2.2
    simp [b, Rank.number] at h₁
    simp [b', Rank.number] at h₂
    omega

private theorem FullSidedWait.not_second_classSizes (h : FullSidedWait c (n + 1)) (hn : 2 ≤ n)
    (hs : c.classSize c.fixedClass = (n : ℤ) + 2)
    (ht : ∀ r : Fin 3, r ≠ c.fixedClass → c.classSize r = (n : ℤ) + 1) : False := by
  have hpos : 0 < n := by omega
  have hf := h.interiorFloor_le
  by_cases hs₂ : c.fixedClass = 2
  · have htrip {i : Rank n} (hi : i.residue ≠ c.fixedClass) :
        ∃ (j : Rank n) (p : MeldPlacement n) (k : Rank n),
          p.Nonneg ∧ p.hand = c + Hand.tile i - Hand.pair j ∧
          k.residue = c.fixedClass ∧ 0 < p.trip k := by
      obtain ⟨j, hj⟩ := h.draw i
      obtain ⟨hj', hij⟩ := hj.residues_of_nonfixed hi
      obtain ⟨p, hp, he⟩ := hj
      have he' : p.hand.classSize c.fixedClass = (n : ℤ) + 2 := by simp [he, hi, hj', hs]
      obtain ⟨k, hk, htk⟩ := triplet_of_small_pair_class hp he hij (ht _ hj') he'
      exact ⟨j, p, k, hp, he, hk, htk⟩
    obtain ⟨i, hi⟩ := Rank.residue_surjective hpos 0
    obtain ⟨j, p, k, hp, he, hk, htk⟩ := htrip (by simp [hi, hs₂] : i.residue ≠ c.fixedClass)
    have hck : 3 ≤ c k := by
      have hb := p.three_le_of_trip hp htk
      have hik : i ≠ k := fun hh ↦ by simp [hh, hk, hs₂] at hi
      have hjk : j ≠ k := by
        intro heq
        have hj : DrawPair c i k := ⟨p, hp, heq ▸ he⟩
        exact (hj.residues_of_nonfixed (by simp [hi, hs₂])).1 hk
      simpa [he, hik.symm, hjk.symm] using hb
    have hk₂ : k.residue = 2 := hk.trans hs₂
    have hb := sub_interiorFloor_le_classSize hf k
    rw [interiorFloor_interior (Rank.isInterior_of_residue_two hk₂), hk, hs,
      interiorFloor_classSize hpos, hs₂] at hb
    simp at hb
    have hcke : c k = 3 := by omega
    let d := c - Hand.triplet k
    apply adjacent_missing_rank_conflict (d := d) hn (by simp [d, hcke]) hk₂
    intro i' hi'
    obtain ⟨j', p', k', hp', he', hk', htk'⟩ := htrip (by simpa [hs₂] using hi')
    have hck' : 3 ≤ c k' := by
      have hb' := p'.three_le_of_trip hp' htk'
      have hj' : DrawPair c i' j' := ⟨p', hp', he'⟩
      have hik' : i' ≠ k' := fun hh ↦ hi' (hh ▸ hk'.trans hs₂)
      have hjk' : j' ≠ k' := fun hh ↦
        (hj'.residues_of_nonfixed (by simpa [hs₂] using hi')).1 (hh ▸ hk')
      simpa [he', hik'.symm, hjk'.symm] using hb'
    have hkk' : k' = k := by
      by_contra hne
      have hb' := add_sub_interiorFloor_le_classSize hf hne (hk.trans hk'.symm)
      have hf' := interiorFloor_le_one k'
      have hf'' := interiorFloor_le_one k
      rw [hk', hs, interiorFloor_classSize hpos, hs₂] at hb'
      simp at hb'
      omega
    subst k'
    have hm := p'.meldable_subTriplet hp' htk'
    refine ⟨j', ?_⟩
    rw [he'] at hm
    unfold DrawPair
    convert hm using 1
    funext l
    simp [d]
    ring
  · have hre : (2 : Fin 3) ≠ c.fixedClass := Ne.symm hs₂
    have hclass := ht 2 hre
    have hbound (i : Rank n) (hi : i.residue = 2) : c i ≤ 2 := by
      have hb := sub_interiorFloor_le_classSize hf i
      rw [interiorFloor_interior (Rank.isInterior_of_residue_two hi), hi, hclass,
        interiorFloor_classSize hpos] at hb
      simp at hb
      omega
    let a : Rank n := Rank.ofClass 2 ⟨0, hpos⟩
    let b : Rank n := Rank.ofClass 2 ⟨1, by omega⟩
    have ha : a.residue = 2 := Rank.residue_ofClass _ _
    have hb : b.residue = 2 := Rank.residue_ofClass _ _
    have hab : a ≠ b := fun he ↦ by
      have hc := Rank.ofClass_injective 2 he
      exact (Nat.zero_ne_one (congrArg Fin.val hc))
    have hex : ∃ i : Rank n, i.residue = 2 ∧ c i ≤ 1 := by
      by_contra! hne
      have hsum := add_sub_interiorFloor_le_classSize hf hab (hb.trans ha.symm)
      have hau := hne a ha
      have hbv := hne b hb
      simp [ha, hclass, interiorFloor_classSize hpos, interiorFloor_interior
        (Rank.isInterior_of_residue_two ha), interiorFloor_interior
        (Rank.isInterior_of_residue_two hb)] at hsum
      omega
    obtain ⟨i, hi, hci⟩ := hex
    obtain ⟨j, hj⟩ := h.draw i
    obtain ⟨hj', hij⟩ := hj.residues_of_nonfixed (hi.symm ▸ hre)
    obtain ⟨p, hp, he⟩ := hj
    have he' : p.hand.classSize 2 = (n : ℤ) + 2 := by
      have hj₂ : j.residue ≠ 2 := fun h ↦ hij (hi.trans h.symm)
      simp [he, hi, hj₂, hclass]
      omega
    obtain ⟨k, hk, htk⟩ := triplet_of_small_pair_class hp he hij (ht _ hj') he'
    have hpk := p.three_le_of_trip hp htk
    have hc := hbound k hk
    have hkj : k ≠ j := fun e ↦ hij (hi.trans (e ▸ hk).symm)
    by_cases hki : k = i
    · subst k
      simp [he, hkj] at hpk
      omega
    · simp [he, hkj, hki] at hpk
      omega

/-- At order at least two, a full-sided wait with (n+1) melds has (n) tiles in the
fixed class and (n+2) in each of the other classes. -/
public theorem FullSidedWait.classSizes_n_plus_one (h : FullSidedWait c (n + 1))
    (hn : 2 ≤ n) :
    c.classSize c.fixedClass = n ∧ ∀ r : Fin 3, r ≠ c.fixedClass → c.classSize r = (n : ℤ) + 2 := by
  have hpos : 0 < n := by omega
  have hcase (x : Fin 3) (hx : x ≠ c.fixedClass) :=
    h.classSizes_two_cases hpos (y := c.partnerClass x) hx (by
      intro he
      apply hx
      have hf := c.partnerClass_involutive x
      rwa [he, (c.partnerClass_eq_self_iff _).2 rfl, eq_comm] at hf)
      (fun he ↦ hx ((c.partnerClass_eq_self_iff x).1 he.symm))
  have ho (x : Fin 3) (hx : x ≠ c.fixedClass) :
      c.classSize c.fixedClass = n ∧ c.classSize x = (n : ℤ) + 2 := by
    rcases hcase x hx with ⟨hs, h₁, _⟩ | ⟨hs, h₁, h₂⟩
    · exact ⟨hs, h₁⟩
    · exfalso
      apply h.not_second_classSizes hn hs
      intro r hr
      by_cases he : r = x
      · simpa [he] using h₁
      · simpa [c.partnerClass_eq hx hr (Ne.symm he)] using h₂
  obtain ⟨x, hx⟩ : ∃ x : Fin 3, x ≠ c.fixedClass := by
    by_cases h0 : c.fixedClass = 0
    · exact ⟨1, by simp [h0]⟩
    · exact ⟨0, Ne.symm h0⟩
  exact ⟨(ho x hx).1, fun r hr ↦ (ho r hr).2⟩

end Ninegates
