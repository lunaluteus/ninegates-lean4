/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Classification.Sizes
public import Ninegates.DrawPair
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Winning pairs at meld count (n+1)

At order at least two, each interchanging class has a unique possible pair rank. Removing both
pairs leaves a sequence hand, and moving a tile from either pair rank within its residue class
preserves sequential meldability. This follows the Two Pillars and draw-pair arguments of
*Beyond Nine Gates*.
-/

namespace Ninegates

open scoped BigOperators

variable {n m : ℕ} {c : Hand n} {x y : Fin 3} {p q : Rank n}

private theorem Hand.eq_of_le_of_size_eq {a b : Hand n} (hle : a ≤ b) (he : a.size = b.size) :
    a = b := by
  funext i
  by_contra hne
  have hlt : a i < b i := lt_of_le_of_ne (hle i) hne
  have hs : a.size < b.size :=
    Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
  omega

private theorem MeldPlacement.sum_seq_eq_classSize_of_no_trip {P : MeldPlacement n}
    {r : Fin 3} (h : ∀ i, i.residue = r → P.trip i = 0) :
    ∑ i, P.seq i = P.hand.classSize r := by
  rw [P.classSize_hand]
  have hs : (∑ i ∈ Finset.univ.filter (fun i : Rank n ↦ i.residue = r), P.trip i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ h i (Finset.mem_filter.mp hi).2
  simp [hs]

private theorem MeldPlacement.trip_eq_zero_of_hand_lt {P : MeldPlacement n} (h : P.Nonneg)
    {i : Rank n} (hi : P.hand i < 3) : P.trip i = 0 := by
  have ht : 0 ≤ P.trip i := h.2 i
  by_contra hpos
  exact (not_le_of_gt hi) (P.three_le_of_trip h (by omega))

private theorem DrawPair.residue_eq_fixed {i j : Rank n} (h : DrawPair c i j)
    (hi : i.residue = c.fixedClass) : j.residue = c.fixedClass := by
  rw [h.residue_eq, hi, (c.partnerClass_eq_self_iff _).2 rfl]

/-- A fixed-class rank of a full-sided `(n,n+1)`-wait has at most two tiles. -/
public theorem FullSidedWait.fixedClass_multiplicity_le_two (h : FullSidedWait c (n + 1))
    (hn : 2 ≤ n) {i : Rank n} (hi : i.residue = c.fixedClass) : c i ≤ 2 := by
  have hb := sub_interiorFloor_le_classSize h.interiorFloor_le i
  rw [hi, (h.classSizes_n_plus_one hn).1, interiorFloor_classSize (by omega)] at hb
  have hf := interiorFloor_le_one i
  split at hb <;> omega

/-- At most one fixed-class rank can have multiplicity at least two. -/
public theorem FullSidedWait.fixedClass_pair_unique (h : FullSidedWait c (n + 1))
    (hn : 2 ≤ n) {i j : Rank n} (hi : i.residue = c.fixedClass) (hj : j.residue = c.fixedClass)
    (hci : 2 ≤ c i) (hcj : 2 ≤ c j) : i = j := by
  by_contra hne
  have hb := add_sub_interiorFloor_le_classSize h.interiorFloor_le hne (hj.trans hi.symm)
  rw [hi, (h.classSizes_n_plus_one hn).1, interiorFloor_classSize (by omega)] at hb
  have hfi := interiorFloor_le_one i
  have hfj := interiorFloor_le_one j
  split at hb <;> omega

private theorem FullSidedWait.trip_unique (h : FullSidedWait c (n + 1)) (hn : 2 ≤ n)
    {i j : Rank n} (hr : i.residue ≠ c.fixedClass) (he : j.residue = i.residue)
    (hi : 3 ≤ c i) (hj : 3 ≤ c j) : i = j := by
  by_contra hne
  have hb := add_sub_interiorFloor_le_classSize h.interiorFloor_le hne he
  rw [(h.classSizes_n_plus_one hn).2 _ hr, interiorFloor_classSize (by omega)] at hb
  have hfi := interiorFloor_le_one i
  have hfj := interiorFloor_le_one j
  split at hb <;> omega

private theorem FullSidedWait.fixedDraw_no_fixed_triplet (h : FullSidedWait c (n + 1))
    (hn : 2 ≤ n) {i j : Rank n} (hi : i.residue = c.fixedClass) {P : MeldPlacement n}
    (hp : P.Nonneg) (he : P.hand = c + Hand.tile i - Hand.pair j)
    {k : Rank n} (hk : k.residue = c.fixedClass) : P.trip k = 0 := by
  apply P.trip_eq_zero_of_hand_lt hp
  have hc := h.fixedClass_multiplicity_le_two hn hk
  by_cases hik : k = i
  · subst k
    by_cases hij : i = j
    · subst j
      simp [he]
      omega
    · have hd : DrawPair c i j := ⟨P, hp, he⟩
      have hcj := hd.two_le hij
      have hj := hd.residue_eq_fixed hi
      have hci : c i < 2 := by
        by_contra! hle
        exact hij (h.fixedClass_pair_unique hn hi hj hle hcj)
      simp [he, hij]
      omega
  · by_cases hjk : k = j
    · subst k
      simp [he, hik]
      omega
    · simp [he, hik, hjk]
      omega

private theorem FullSidedWait.fixedDraw_triplet (h : FullSidedWait c (n + 1))
    (hn : 2 ≤ n) {i j : Rank n} (hi : i.residue = c.fixedClass) {P : MeldPlacement n}
    (hp : P.Nonneg) (he : P.hand = c + Hand.tile i - Hand.pair j)
    {r : Fin 3} (hr : r ≠ c.fixedClass) :
    ∃ k : Rank n, k.residue = r ∧ 0 < P.trip k ∧ 3 ≤ c k := by
  have hj := DrawPair.residue_eq_fixed (c := c) (i := i) (j := j) ⟨P, hp, he⟩ hi
  obtain ⟨hs, hu⟩ := h.classSizes_n_plus_one hn
  have hcount := P.sum_seq_eq_classSize_of_no_trip fun k hk ↦
    h.fixedDraw_no_fixed_triplet hn hi hp he hk
  simp [he, hi, hj, hs] at hcount
  have hs' : P.hand.classSize r = (n : ℤ) + 2 := by simp [he, hi, hj, hr.symm, hu _ hr]
  obtain ⟨k, hk, hkt⟩ := P.exists_triplet_of_lt_classSize
    (by omega : (∑ i, P.seq i) < P.hand.classSize r)
  have hki : k ≠ i := fun hki ↦ hr (hk.symm.trans (hki ▸ hi))
  have hkj : k ≠ j := fun hkj ↦ hr (hk.symm.trans (hkj ▸ hj))
  exact ⟨k, hk, hkt, by simpa [he, hki, hkj] using P.three_le_of_trip hp hkt⟩

/-- The two possible interchanging pair ranks and their role in all fixed-class wins. -/
public structure Pillars (c : Hand n) (x y : Fin 3) (p q : Rank n) : Prop where
  p_residue : p.residue = x
  q_residue : q.residue = y
  p_ge : 3 ≤ c p
  q_ge : 3 ≤ c q
  p_unique : ∀ i : Rank n, i.residue = x → 2 ≤ c i → i = p
  q_unique : ∀ i : Rank n, i.residue = y → 2 ≤ c i → i = q
  fixed_decomp : ∀ (i j : Rank n) (P : MeldPlacement n), i.residue = c.fixedClass →
    P.Nonneg → P.hand = c + Hand.tile i - Hand.pair j →
      j.residue = c.fixedClass ∧ P.trip = Hand.tile p + Hand.tile q ∧
        (∑ k, P.seq k) = (n : ℤ) - 1

private theorem MeldPlacement.sequenceHand_eq_sub_triplets {P : MeldPlacement n}
    (ht : P.trip = Hand.tile p + Hand.tile q) :
    sequenceHand P.seq = P.hand - Hand.triplet p - Hand.triplet q := by
  funext i
  simp only [MeldPlacement.hand, ht, Pi.add_apply, Pi.sub_apply,
    Hand.tile_apply, Hand.triplet_apply]
  split_ifs <;> omega

/-- Every fixed-class draw leaves a sequence hand after removing the winning pair and
both pillar triplets. -/
public theorem Pillars.fixed_draw (hpq : Pillars c x y p q) (h : FullSidedWait c m)
    (i : Rank n) (hi : i.residue = c.fixedClass) :
    ∃ j, j.residue = c.fixedClass ∧
      SequentiallyMeldable (c + Hand.tile i - Hand.pair j - Hand.triplet p - Hand.triplet q) := by
  obtain ⟨j, P, hP, he⟩ := h.draw i
  obtain ⟨hj, ht, _⟩ := hpq.fixed_decomp i j P hi hP he
  exact ⟨j, hj, P.seq, hP.1, he ▸ P.sequenceHand_eq_sub_triplets ht⟩

private theorem FullSidedWait.pillars_aux (h : FullSidedWait c (n + 1)) (hn : 2 ≤ n)
    (hx : x ≠ c.fixedClass) (hy : y ≠ c.fixedClass) (hxy : x ≠ y) :
    ∃ p q : Rank n, p.residue = x ∧ q.residue = y ∧ 3 ≤ c p ∧ 3 ≤ c q ∧
      ∀ (i j : Rank n) (P : MeldPlacement n), i.residue = c.fixedClass →
        P.Nonneg → P.hand = c + Hand.tile i - Hand.pair j →
          j.residue = c.fixedClass ∧ P.trip = Hand.tile p + Hand.tile q ∧
            (∑ k, P.seq k) = (n : ℤ) - 1 := by
  obtain ⟨i, hi⟩ := Rank.residue_surjective (by omega : 0 < n) c.fixedClass
  obtain ⟨j, P, hP, he⟩ := h.draw i
  obtain ⟨p, hp, _, hcp⟩ := h.fixedDraw_triplet hn hi hP he hx
  obtain ⟨q, hq, _, hcq⟩ := h.fixedDraw_triplet hn hi hP he hy
  have hpq : p ≠ q := fun h ↦ hxy (hp.symm.trans (h ▸ hq))
  refine ⟨p, q, hp, hq, hcp, hcq, ?_⟩
  intro i j P hi hP he
  have hj := DrawPair.residue_eq_fixed (c := c) (i := i) (j := j) ⟨P, hP, he⟩ hi
  obtain ⟨hs, _⟩ := h.classSizes_n_plus_one hn
  have hseq := P.sum_seq_eq_classSize_of_no_trip fun k hk ↦
    h.fixedDraw_no_fixed_triplet hn hi hP he hk
  have hseq' : (∑ k, P.seq k) = (n : ℤ) - 1 := by
    simp [he, hi, hj, hs] at hseq
    omega
  have hsize := P.size_hand
  have hc := h.size_eq
  have htrip : Hand.size P.trip = 2 := by
    simp [he, hc, hseq'] at hsize
    exact (by omega : (∑ k, P.trip k) = 2)
  obtain ⟨p', hp', htp', hcp'⟩ := h.fixedDraw_triplet hn hi hP he hx
  obtain ⟨q', hq', htq', hcq'⟩ := h.fixedDraw_triplet hn hi hP he hy
  have hp'e : p' = p := h.trip_unique hn (hp'.symm ▸ hx) (hp.trans hp'.symm) hcp' hcp
  have hq'e : q' = q := h.trip_unique hn (hq'.symm ▸ hy) (hq.trans hq'.symm) hcq' hcq
  subst p' q'
  refine ⟨hj, (Hand.eq_of_le_of_size_eq ?_ ?_).symm, hseq'⟩
  · intro k
    by_cases hkp : k = p
    · subst k
      simpa [hpq] using (by omega : 1 ≤ P.trip p)
    · by_cases hkq : k = q
      · subst k
        simpa [hpq.symm] using (by omega : 1 ≤ P.trip q)
      · simpa [hkp, hkq] using hP.2 k
  · simp [htrip]

private theorem FullSidedWait.pillar_pair_unique (h : FullSidedWait c (n + 1))
    (hn : 2 ≤ n) {p q : Rank n} (hxp : p.residue ≠ c.fixedClass) (hxq : q.residue ≠ c.fixedClass)
    (hpq : p ≠ q) (hcp : 3 ≤ c p)
    (hd : ∀ (i : Rank n), i.residue = c.fixedClass →
      ∃ j, j.residue = c.fixedClass ∧
        DrawPair (c - Hand.triplet p - Hand.triplet q) i j)
    {r : Rank n} (hr : r.residue = p.residue) (hcr : 2 ≤ c r) : r = p := by
  by_contra hne
  have hb := add_sub_interiorFloor_le_classSize h.interiorFloor_le hne hr.symm
  obtain ⟨_, hs⟩ := h.classSizes_n_plus_one hn
  rw [hr, hs _ hxp, interiorFloor_classSize (by omega)] at hb
  have hfp := interiorFloor_le_one p
  have hfr := interiorFloor_le_one r
  have hrb : IsBoundaryClass p.residue := by
    intro he
    simp [he] at hb
    omega
  have hpi : p.IsInterior := by
    by_contra hni
    rw [interiorFloor_boundary ((p.not_isInterior_iff_isBoundary).1 hni),
      ite_eq_right hrb] at hb
    omega
  have hcp' : c p = 3 := by
    rw [ite_eq_right hrb] at hb
    omega
  let d := c - Hand.triplet p - Hand.triplet q
  have hdp : d p = 0 := by simp [d, hcp', hpq]
  obtain ⟨hlo, hhi⟩ := Rank.two_le_of_interior_boundaryClass hpi hrb
  obtain ⟨a, b, ha, hb, has, hbs⟩ := Rank.exists_residue_on_both_sides hlo hhi hxp.symm
  obtain ⟨u, hu, hau⟩ := hd a has
  obtain ⟨v, hv, hbv⟩ := hd b hbs
  obtain ⟨_, _, hl, hh⟩ := waits_across_missing_rank hdp ha hb hau hbv
  have hpu := (hl ha hau).1
  have hvp := (hh hb hbv).1
  have huu := hau.two_le (lt_trans ha hpu).ne
  have hvv := hbv.two_le (lt_trans hvp hb).ne'
  have hup : u ≠ p := fun he ↦ hxp (he ▸ hu)
  have huq : u ≠ q := fun he ↦ hxq (he ▸ hu)
  have hvp' : v ≠ p := fun he ↦ hxp (he ▸ hv)
  have hvq : v ≠ q := fun he ↦ hxq (he ▸ hv)
  have heu : 2 ≤ c u := by simpa [hup, huq] using huu
  have hev : 2 ≤ c v := by simpa [hvp', hvq] using hvv
  exact (lt_trans hvp hpu).ne' (h.fixedClass_pair_unique hn hu hv heu hev)

/-- There is one possible pair rank in each interchanging class. In each winning placement
of a fixed-class draw, the only triplets are one at each of these two ranks. -/
public theorem FullSidedWait.pillars (h : FullSidedWait c (n + 1)) (hn : 2 ≤ n)
    (hx : x ≠ c.fixedClass) (hy : y ≠ c.fixedClass) (hxy : x ≠ y) :
    ∃ p q : Rank n, Pillars c x y p q := by
  obtain ⟨p, q, hp, hq, hcp, hcq, hdecomp⟩ := h.pillars_aux hn hx hy hxy
  have hpq : p ≠ q := fun he ↦ hxy (hp.symm.trans (he ▸ hq))
  have hxp : p.residue ≠ c.fixedClass := hp.symm ▸ hx
  have hxq : q.residue ≠ c.fixedClass := hq.symm ▸ hy
  have hdraw (i : Rank n) (hi : i.residue = c.fixedClass) :
      ∃ j, j.residue = c.fixedClass ∧
        DrawPair (c - Hand.triplet p - Hand.triplet q) i j := by
    obtain ⟨j, P, hP, he⟩ := h.draw i
    obtain ⟨hj, ht, _⟩ := hdecomp i j P hi hP he
    refine ⟨j, hj, SequentiallyMeldable.meldable ⟨P.seq, hP.1, ?_⟩⟩
    have he' : sequenceHand P.seq =
        c + Hand.tile i - Hand.pair j - Hand.triplet p - Hand.triplet q :=
      he ▸ P.sequenceHand_eq_sub_triplets ht
    rw [he']
    funext k
    simp
    ring
  refine ⟨p, q, hp, hq, hcp, hcq, ?_, ?_, hdecomp⟩
  · intro r hr hcr
    exact h.pillar_pair_unique hn hxp hxq hpq hcp hdraw (hr.trans hp.symm) hcr
  · intro r hr hcr
    have hdraw' (i : Rank n) (hi : i.residue = c.fixedClass) :
        ∃ j, j.residue = c.fixedClass ∧
          DrawPair (c - Hand.triplet q - Hand.triplet p) i j := by
      simpa only [sub_right_comm c (Hand.triplet q) (Hand.triplet p)] using hdraw i hi
    exact h.pillar_pair_unique hn hxq hxp hpq.symm hcq hdraw' (hr.trans hq.symm) hcr

/-- The draw edges, unique two-pair decomposition, and sequence moves at meld count (n+1). -/
public structure DrawPairNPlusOne (c : Hand n) (x y : Fin 3) (p q : Rank n) : Prop where
  edges_p : ∀ i j : Rank n, i.residue = x → (DrawPair c i j ↔ j = q)
  edges_q : ∀ i j : Rank n, i.residue = y → (DrawPair c i j ↔ j = p)
  bidirectional : ∀ a b : Rank n, a ≠ b → (DrawPair c a b ∧ DrawPair c b a ↔
    (a = p ∧ b = q) ∨ (a = q ∧ b = p))
  two_pair : ∀ a b : Rank n, TwoPairDecomposition c a b ↔
    (a = p ∧ b = q) ∨ (a = q ∧ b = p)
  sequential : ∃ σ : SeqStart n → ℤ, 0 ≤ σ ∧
    sequenceHand σ = c - Hand.pair p - Hand.pair q ∧ (∑ k, σ k) = n
  move_p : ∀ i : Rank n, i.residue = x →
    SequentiallyMeldable (c - Hand.pair p - Hand.pair q - Hand.tile p + Hand.tile i)
  move_q : ∀ i : Rank n, i.residue = y →
    SequentiallyMeldable (c - Hand.pair p - Hand.pair q - Hand.tile q + Hand.tile i)

private theorem FullSidedWait.pillar_edges (h : FullSidedWait c (n + 1))
    (hx : x ≠ c.fixedClass) (hy : y ≠ c.fixedClass) (hxy : x ≠ y)
    (hq : ∀ i : Rank n, i.residue = y → 2 ≤ c i → i = q)
    (i j : Rank n) (hi : i.residue = x) : DrawPair c i j ↔ j = q := by
  have forward (j' : Rank n) (hj : DrawPair c i j') : j' = q := by
    have hr : j'.residue = y := by rw [hj.residue_eq, hi, c.partnerClass_eq hx hy hxy]
    have hne : i ≠ j' := fun he ↦ hxy (hi.symm.trans (he ▸ hr))
    exact hq j' hr (hj.two_le hne)
  refine ⟨forward j, ?_⟩
  rintro rfl
  obtain ⟨j', hj⟩ := h.draw i
  exact forward j' hj ▸ hj

private theorem FullSidedWait.pillar_move (h : FullSidedWait c (n + 1)) (hn : 2 ≤ n)
    (hx : x ≠ c.fixedClass) (hy : y ≠ c.fixedClass) (hxy : x ≠ y)
    (hq : q.residue = y) (hpu : ∀ i : Rank n, i.residue = x → 2 ≤ c i → i = p)
    {i : Rank n} (hi : i.residue = x) (hi' : DrawPair c i q) :
    SequentiallyMeldable (c - Hand.pair p - Hand.pair q - Hand.tile p + Hand.tile i) := by
  obtain ⟨P, hP, he⟩ := hi'
  obtain ⟨hs, hcs⟩ := h.classSizes_n_plus_one hn
  have h0 : ∀ k : Rank n, k.residue = c.fixedClass → P.trip k = 0 := by
    intro k hk
    have hki : k ≠ i := fun e ↦ hx (hi.symm.trans (e ▸ hk))
    have hkq : k ≠ q := fun e ↦ hy (hq.symm.trans (e ▸ hk))
    have hck := h.fixedClass_multiplicity_le_two hn hk
    exact P.trip_eq_zero_of_hand_lt hP (by simpa [he, hki, hkq] using (by omega : c k < 3))
  have hsn : (∑ k, P.seq k) = (n : ℤ) :=
    (P.sum_seq_eq_classSize_of_no_trip h0).trans (by simp [he, hi, hx, hq, hy, hs])
  have hsx : P.hand.classSize x = (n : ℤ) + 3 := by
    simp [he, hi, hq, hxy.symm, hcs x hx]
    omega
  obtain ⟨k, hk, hkt⟩ := P.exists_triplet_of_lt_classSize
    (by omega : (∑ j, P.seq j) < P.hand.classSize x)
  have hkq : k ≠ q := fun e ↦ hxy (hk.symm.trans (e ▸ hq))
  have hck : 2 ≤ c k := by
    have hpk := P.three_le_of_trip hP hkt
    by_cases hki : k = i
    · subst k
      simp [he, hkq] at hpk
      omega
    · simp [he, hki, hkq] at hpk
      omega
  have hkp := hpu k hk hck
  subst k
  have htrip : Hand.size P.trip = 1 := by
    have hsize := P.size_hand
    have hc := h.size_eq
    simp [he, hc, hsn] at hsize
    exact (by omega : (∑ k, P.trip k) = 1)
  have ht : P.trip = Hand.tile p := by
    symm
    refine Hand.eq_of_le_of_size_eq ?_ (by simp [htrip])
    intro k
    by_cases hkp : k = p
    · subst k
      simpa using (by omega : 1 ≤ P.trip p)
    · simpa [hkp] using hP.2 k
  refine ⟨P.seq, hP.1, ?_⟩
  have hd : sequenceHand P.seq = P.hand - Hand.triplet p := by
    funext k
    simp only [MeldPlacement.hand, ht, Pi.sub_apply, Hand.triplet_apply, Hand.tile_apply]
    split <;> simp
  rw [hd, he]
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Hand.pair_apply, Hand.triplet_apply, Hand.tile_apply]
  split_ifs <;> omega

/-- At order at least two and meld count (n+1), all interchanging draws use the opposite
pillar. The pillars give the unique bidirectional edge between distinct ranks and their
sequence remainder permits all same-class tile moves. -/
public theorem FullSidedWait.draw_pair_n_plus_one (h : FullSidedWait c (n + 1)) (hn : 2 ≤ n)
    (hx : x ≠ c.fixedClass) (hy : y ≠ c.fixedClass) (hxy : x ≠ y) :
    ∃ p q : Rank n, Pillars c x y p q ∧ DrawPairNPlusOne c x y p q := by
  obtain ⟨p, q, hpq⟩ := h.pillars hn hx hy hxy
  have hne : p ≠ q := fun e ↦ hxy (hpq.p_residue.symm.trans (e ▸ hpq.q_residue))
  have hep := h.pillar_edges hx hy hxy hpq.q_unique
  have heq := h.pillar_edges hy hx hxy.symm hpq.p_unique
  have hforward : DrawPair c p q := (hep p q hpq.p_residue).2 rfl
  have hbackward : DrawPair c q p := (heq q p hpq.q_residue).2 rfl
  have hbi (a b : Rank n) (hab : a ≠ b) :
      DrawPair c a b ∧ DrawPair c b a ↔ (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases hf : a.residue = c.fixedClass
      · exact False.elim (hab (h.fixedClass_pair_unique hn hf (h₁.residue_eq_fixed hf)
          (h₂.two_le hab.symm) (h₁.two_le hab)))
      · by_cases ha : a.residue = x
        · have hb := (hep a b ha).1 h₁
          subst b
          exact Or.inl ⟨(heq q a hpq.q_residue).1 h₂, rfl⟩
        · have hay : a.residue = y := by
            have := a.residue.isLt
            have := c.fixedClass.isLt
            have := x.isLt
            have := y.isLt
            simp only [Fin.ext_iff] at *
            omega
          have hb := (heq a b hay).1 h₁
          subst b
          exact Or.inr ⟨(hep p a hpq.p_residue).1 h₂, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hforward, hbackward⟩
      · exact ⟨hbackward, hforward⟩
  have htp (a b : Rank n) : TwoPairDecomposition c a b ↔
      (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
    by_cases hab : a = b
    · subst b
      constructor
      · intro hd
        exact (hd.1 rfl).elim
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact (hne (ha.symm.trans hb)).elim
        · exact (hne (hb.symm.trans ha)).elim
    · exact (bidirectional_iff_twoPair hab).symm.trans (hbi a b hab)
  have hmp (i : Rank n) (hi : i.residue = x) :=
    h.pillar_move hn hx hy hxy hpq.q_residue hpq.p_unique hi ((hep i q hi).2 rfl)
  have hmq (i : Rank n) (hi : i.residue = y) :
      SequentiallyMeldable (c - Hand.pair p - Hand.pair q - Hand.tile q + Hand.tile i) := by
    have hm := h.pillar_move hn hy hx hxy.symm hpq.p_residue hpq.q_unique hi ((heq i p hi).2 rfl)
    simpa only [sub_right_comm c (Hand.pair q) (Hand.pair p)] using hm
  refine ⟨p, q, hpq, hep, heq, hbi, htp, ?_, hmp, hmq⟩
  obtain ⟨σ, hσ, he⟩ := hmp p hpq.p_residue
  have hσ' : sequenceHand σ = c - Hand.pair p - Hand.pair q := by simpa using he
  refine ⟨σ, hσ, hσ', ?_⟩
  have hs := congrArg Hand.size hσ'
  simp [h.size_eq] at hs
  omega

end Ninegates
