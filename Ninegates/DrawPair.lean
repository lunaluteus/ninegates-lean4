/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Congruence
public import Ninegates.MeldMove
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Incoming intervals and two-pair decompositions

The draw-pair graph is convex along each residue class. Two consecutive
edges yield a bidirectional edge by carrying a triplet along that interval.
These are the graph arguments in *Beyond Nine Gates* (arXiv:2611.06944).
-/

namespace Ninegates

variable {n m : ℕ} {c : Hand n} {i j k p q : Rank n}

/-- If the winning pair rank is fixed, changing the drawn rank just moves one tile. -/
private theorem move_draw_remainder (c : Hand n) (i j q : Rank n) :
    move (c + Hand.tile i - Hand.pair q) i j = c + Hand.tile j - Hand.pair q := by
  unfold move
  abel

/-- An edge also determines the draw class from the pair class. -/
public theorem DrawPair.draw_residue_eq (h : DrawPair c i q) :
    i.residue = c.partnerClass q.residue := by
  rw [h.residue_eq, c.partnerClass_involutive]

/-- The incoming draws for a given pair rank form an interval in their residue class. -/
public theorem DrawPair.incoming_interval (hi : DrawPair c i q) (hj : DrawPair c j q)
    (hik : i.number ≤ k.number) (hkj : k.number ≤ j.number)
    (hkm : k.residue = c.partnerClass q.residue) : DrawPair c k q := by
  let d := c + Hand.tile i - Hand.pair q
  have hi' : Meldable (move d i i) := by simpa only [move_self] using (show Meldable d from hi)
  have hj' : Meldable (move d i j) := by
    dsimp [d]
    rwa [move_draw_remainder]
  have hk' := meldable_move_interval hi' hj' hik hkj
    (hi.draw_residue_eq.trans hkm.symm) (hi.draw_residue_eq.trans hj.draw_residue_eq.symm)
  rwa [move_draw_remainder] at hk'

/-- The two distinct pairs leave a meldable remainder. -/
@[expose] public def TwoPairDecomposition (c : Hand n) (p q : Rank n) : Prop :=
  p ≠ q ∧ Meldable (c - Hand.pair p - Hand.pair q)

private theorem draw_remainder_eq (c : Hand n) (i j : Rank n) :
    c + Hand.tile i - Hand.pair j = (c - Hand.pair i - Hand.pair j) + Hand.triplet i := by
  simp only [Hand.pair, Hand.triplet, two_nsmul, three_nsmul]
  abel

/-- A bidirectional edge between distinct ranks is equivalent to a two-pair decomposition. -/
public theorem bidirectional_iff_twoPair (hne : p ≠ q) :
    DrawPair c p q ∧ DrawPair c q p ↔ TwoPairDecomposition c p q := by
  constructor
  · rintro ⟨hp, hq⟩
    let u := c + Hand.tile p - Hand.pair q
    let v := c + Hand.tile q - Hand.pair p
    have hv : Meldable v := hq
    have hmod : ∀ a ≤ p.number, (u.atRank a) ≡ (v.atRank a) [ZMOD 3] := by
      intro a _
      unfold Int.ModEq
      simp only [u, v, Hand.pair, two_nsmul, Hand.atRank_add, Hand.atRank_sub, Hand.atRank_tile]
      split <;> split <;> omega
    have hseq := (scanSeq_congr_iff u v p.number).mp hmod
    have hU := scan_eq u p
    have hV := scan_eq v p
    have ht := ((meldable_iff_scan v).mp hv).2 p
    have hdiff : u p = v p + 3 := by
      simp only [u, v, Pi.add_apply, Pi.sub_apply, Hand.tile_apply, Hand.pair_apply,
        hne, ite_false, ite_true]
      omega
    rw [hseq _ le_rfl, hseq _ (Nat.sub_le _ _), hseq _ (Nat.sub_le _ _)] at hU
    have htp : 1 ≤ scanTrip u p := by omega
    have hu : Meldable u := hp
    have hrem := (hu.sub_triplet_iff p).mpr htp
    have he : u - Hand.triplet p = c - Hand.pair p - Hand.pair q := by
      dsimp only [u]
      rw [draw_remainder_eq, add_sub_cancel_right]
    exact ⟨hne, he ▸ hrem⟩
  · rintro ⟨_, h⟩
    constructor
    · unfold DrawPair
      rw [draw_remainder_eq]
      exact h.add (.triplet p)
    · unfold DrawPair
      rw [draw_remainder_eq, sub_right_comm]
      exact h.add (.triplet q)

private def twoDraws (c : Hand n) (q i : Rank n) : Hand n :=
  c + Hand.tile q + Hand.tile i

private theorem twoDraws_sub_triplet (c : Hand n) (q i : Rank n) :
    twoDraws c q i - Hand.triplet q = c + Hand.tile i - Hand.pair q := by
  simp only [twoDraws, Hand.pair, Hand.triplet, two_nsmul, three_nsmul]
  abel

private theorem twoDraws_comm (c : Hand n) (q i : Rank n) :
    twoDraws c q i = twoDraws c i q := by
  unfold twoDraws
  abel

private theorem move_twoDraws (c : Hand n) (q i j : Rank n) :
    move (twoDraws c q i) i j = twoDraws c q j := by
  unfold twoDraws move
  abel

private theorem twoDraws_of_edge (h : DrawPair c i q) :
    Meldable (twoDraws c q i) ∧ 1 ≤ scanTrip (twoDraws c q i) q := by
  have hm : Meldable (twoDraws c q i - Hand.triplet q) := by
    rwa [twoDraws_sub_triplet]
  have hh := hm.add (.triplet q)
  rw [sub_add_cancel] at hh
  exact ⟨hh, (hh.sub_triplet_iff q).mp hm⟩

private theorem bidirectional_of_twoDraws
    (h : Meldable (twoDraws c q i)) (hq : 1 ≤ scanTrip (twoDraws c q i) q)
    (hi : 1 ≤ scanTrip (twoDraws c q i) i) : DrawPair c i q ∧ DrawPair c q i := by
  have h₁ := (h.sub_triplet_iff q).mpr hq
  have h₂ := (h.sub_triplet_iff i).mpr hi
  rw [twoDraws_sub_triplet] at h₁
  rw [twoDraws_comm, twoDraws_sub_triplet] at h₂
  exact ⟨h₁, h₂⟩

private theorem carry_triplet_right {i j q : Rank n} (hij : i.number ≤ j.number)
    (hm : i.residue = j.residue)
    (hi : Meldable (twoDraws c q i)) (hj : Meldable (twoDraws c q j))
    (hqi : 1 ≤ scanTrip (twoDraws c q i) q) (hjj : 1 ≤ scanTrip (twoDraws c q j) j) :
    ∃ r : Rank n, i.number ≤ r.number ∧ r.number ≤ j.number ∧ r.residue = i.residue ∧
      DrawPair c r q ∧ DrawPair c q r := by
  generalize hd : j.number - i.number = d
  induction d using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    by_cases ht : 1 ≤ scanTrip (twoDraws c q i) i
    · exact ⟨i, le_rfl, hij, rfl, bidirectional_of_twoDraws hi hqi ht⟩
    · have hlt : i.number < j.number := by
        by_contra h
        have he := Rank.number_injective (by omega : i.number = j.number)
        exact ht (he ▸ hjj)
      have hz : scanTrip (twoDraws c q i) i = 0 := by
        have h := (meldable_iff_scan _).mp hi |>.2 i
        omega
      have hmod := congrArg Fin.val hm
      simp only [Rank.residue] at hmod
      have hjr := j.number_le
      have his := i.number_pos
      have hstep : i.number + 3 ≤ j.number := by omega
      let s : Rank n := ⟨i.number + 2, by omega⟩
      have hs : s.number = i.number + 3 := by simp [s, Rank.number, Nat.add_assoc]
      have hsm : i.residue = s.residue := by
        apply Fin.ext
        simp only [Rank.residue, hs]
        omega
      have hs₁ : Meldable (move (twoDraws c q i) i s) := by
        have hi' : Meldable (move (twoDraws c q i) i i) := by
          simpa only [move_self] using hi
        have hj' : Meldable (move (twoDraws c q i) i j) := by rwa [move_twoDraws]
        exact meldable_move_interval hi' hj' (by omega) (by omega) hsm hm
      have hcarry := scanTrip_move_three_right_ge hi hs hz hs₁ q
      rw [move_twoDraws] at hs₁ hcarry
      obtain ⟨r, hr₁, hr₂, hrm, he⟩ := ih (j.number - s.number) (by omega) (i := s)
        (by omega) (hsm.symm.trans hm) hs₁ (hqi.trans hcarry) rfl
      exact ⟨r, by omega, hr₂, hrm.trans hsm.symm, he⟩

private theorem residue_rev_eq {i j : Rank n} (h : i.residue = j.residue) :
    Rank.residue i.rev = Rank.residue j.rev := by
  have hmod := congrArg Fin.val h
  have hi := i.number_le
  have hj := j.number_le
  apply Fin.ext
  simp only [Rank.residue, Rank.number_rev] at hmod ⊢
  omega

/-- Two consecutive edges yield a bidirectional edge at an intermediate rank. -/
public theorem DrawPair.consecutive_edges (hi : DrawPair c i q) (hj : DrawPair c q j) :
    i.residue = j.residue ∧ ∃ r : Rank n,
      min i.number j.number ≤ r.number ∧ r.number ≤ max i.number j.number ∧
      r.residue = i.residue ∧ DrawPair c r q ∧ DrawPair c q r := by
  have hm := hi.draw_residue_eq.trans hj.residue_eq.symm
  refine ⟨hm, ?_⟩
  have carry {c : Hand n} {i j q : Rank n}
      (hi : DrawPair c i q) (hj : DrawPair c q j) (hij : i.number ≤ j.number)
      (hm : i.residue = j.residue) :=
    carry_triplet_right hij hm (twoDraws_of_edge hi).1
      (twoDraws_comm c j q ▸ (twoDraws_of_edge hj).1) (twoDraws_of_edge hi).2
      (twoDraws_comm c j q ▸ (twoDraws_of_edge hj).2)
  by_cases hij : i.number ≤ j.number
  · simpa only [min_eq_left hij, max_eq_right hij] using carry hi hj hij hm
  · have hji : j.number ≤ i.number := by omega
    have hin := i.number_le
    have hjn := j.number_le
    obtain ⟨r, hr₁, hr₂, hrm, hrq, hqr⟩ :=
      carry hi.reverse hj.reverse (by simp only [Rank.number_rev]; omega) (residue_rev_eq hm)
    have hrn := Rank.number_le r
    simp only [Rank.number_rev] at hr₁ hr₂
    have hres := residue_rev_eq hrm
    refine ⟨r.rev, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [min_eq_right hji, Rank.number_rev]
      omega
    · simp only [max_eq_left hji, Rank.number_rev]
      omega
    · simpa only [Fin.rev_rev] using hres
    · simpa only [Hand.reverse_reverse, Fin.rev_rev] using hrq.reverse
    · simpa only [Hand.reverse_reverse, Fin.rev_rev] using hqr.reverse

/-- Every rank used as a winning pair in a full-sided wait has a self-loop or a
bidirectional edge. -/
public theorem FullSidedWait.bidirectional_or_self (h : FullSidedWait c m)
    (hi : DrawPair c i q) : ∃ r, DrawPair c r q ∧ DrawPair c q r := by
  obtain ⟨j, hj⟩ := h.draw q
  obtain ⟨_, r, _, _, _, hr⟩ := hi.consecutive_edges hj
  exact ⟨r, hr⟩

/-- A winning pair in an interchanging class participates in a two-pair
decomposition with a rank in the other interchanging class. -/
public theorem FullSidedWait.twoPair_of_interchanging (h : FullSidedWait c m)
    (hi : DrawPair c i q) (hq : q.residue ≠ c.fixedClass) :
    ∃ p : Rank n, p.residue = c.partnerClass q.residue ∧ TwoPairDecomposition c p q ∧
      (c - Hand.pair p - Hand.pair q).size = 3 * ((m - 1 : ℕ) : ℤ) := by
  obtain ⟨p, hpq, hqp⟩ := h.bidirectional_or_self hi
  have hm := hqp.residue_eq
  have hne : p ≠ q := by
    rintro rfl
    exact hq ((c.partnerClass_eq_self_iff _).mp hm.symm)
  have htwo := (bidirectional_iff_twoPair hne).mp ⟨hpq, hqp⟩
  have hs := htwo.2.size_nonneg
  simp only [Hand.size_sub, Hand.size_pair, h.size_eq] at hs
  exact ⟨p, hm, htwo, by simp only [Hand.size_sub, Hand.size_pair, h.size_eq]; omega⟩

/-- Every positive-order full-sided wait has a two-pair decomposition. -/
public theorem FullSidedWait.twoPair (h : FullSidedWait c m) (hn : 0 < n) :
    ∃ p q : Rank n, TwoPairDecomposition c p q ∧
      (c - Hand.pair p - Hand.pair q).size = 3 * ((m - 1 : ℕ) : ℤ) := by
  let r := c.fixedClass + 1
  have hr : r ≠ c.fixedClass := by
    have hl := c.fixedClass.isLt
    simp only [r]
    omega
  obtain ⟨i, hir⟩ := Rank.residue_surjective hn r
  obtain ⟨q, hi⟩ := h.draw i
  have hq : q.residue ≠ c.fixedClass := by
    intro hq
    rw [hi.residue_eq] at hq
    have hp := (c.partnerClass_eq_self_iff c.fixedClass).mpr rfl
    have hi' := congrArg c.partnerClass hq
    rw [c.partnerClass_involutive, hp, hir] at hi'
    exact hr hi'
  obtain ⟨p, _, hd, hs⟩ := h.twoPair_of_interchanging hi hq
  exact ⟨p, q, hd, hs⟩

end Ninegates
