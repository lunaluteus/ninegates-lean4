/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Classification.OrderOne
public import Ninegates.Abundance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Abel
import Mathlib.Tactic.SplitIfs

/-!
# Minimal full-sided waits

Canonical meld decompositions give a uniform multiplicity bound for minimal
waits. The family with multiplicities `(3,2,…,2)` supplies a lower bound on
the largest possible meld count, as in *Beyond Nine Gates* (arXiv:2611.06944).
-/

namespace Ninegates

variable {n m : ℕ} {c : Hand n}

/-- Adding any meldable hand to a full-sided wait preserves full-sidedness. -/
public theorem FullSidedWait.add_meldable {d : Hand n} (h : FullSidedWait c m)
    (hd : Meldable d) : ∃ m', FullSidedWait (c + d) m' := by
  have hsize := h.size_eq
  obtain ⟨k, hk⟩ := hd.size_dvd
  have hk0 := hd.size_nonneg
  refine ⟨m + k.toNat, fun i ↦ add_nonneg (h.nonneg i) (hd.nonneg i), ?_, fun i ↦ ?_⟩
  · simp only [Hand.size_add, Int.natCast_add]
    omega
  · obtain ⟨j, hij⟩ := h.draw i
    refine ⟨j, ?_⟩
    unfold DrawPair at hij ⊢
    convert hij.add hd using 1
    abel

/-- A minimal full-sided wait has no smaller full-sided wait obtained by
removing a nonzero meldable hand. -/
public structure MinimalFullSidedWait (c : Hand n) (m : ℕ) : Prop where
  /-- The hand wins on every draw with the specified meld count. -/
  wait : FullSidedWait c m
  /-- Any meldable subtraction that preserves a full-sided wait is zero. -/
  minimal : ∀ ⦃d : Hand n⦄ ⦃m' : ℕ⦄,
    Meldable d → FullSidedWait (c - d) m' → d = 0

private theorem sequenceHand_single (s : SeqStart n) :
    sequenceHand (fun j ↦ if j = s then 1 else 0) = sequence s := by
  classical
  simp [sequenceHand, ite_smul, Finset.sum_ite_eq']

private theorem MeldPlacement.meldable_subSequence {p : MeldPlacement n} (hp : p.Nonneg)
    {s : SeqStart n} (hs : 0 < p.seq s) : Meldable (p.hand - sequence s) := by
  let δ : SeqStart n → ℤ := fun j ↦ if j = s then 1 else 0
  refine ⟨⟨p.seq - δ, p.trip⟩, ⟨fun j ↦ ?_, hp.2⟩, ?_⟩
  · have hj := hp.1 j
    by_cases h : j = s
    · subst j
      simp [δ]
      omega
    · simpa [δ, h] using hj
  · funext i
    simp only [MeldPlacement.hand, sequenceHand_sub, sequenceHand_single, δ, Pi.sub_apply]
    omega

private theorem meldable_sequence (s : SeqStart n) : Meldable (sequence s) := by
  refine SequentiallyMeldable.meldable ⟨fun j ↦ if j = s then 1 else 0, ?_,
    sequenceHand_single s⟩
  intro j
  by_cases h : j = s <;> simp [h]

private theorem Meldable.exists_removable_meld {d : Hand n} (hd : Meldable d) (hne : d ≠ 0) :
    (∃ i, Meldable (d - Hand.triplet i)) ∨ ∃ s, Meldable (d - sequence s) := by
  obtain ⟨p, hp, rfl⟩ := hd
  by_cases ht : ∃ i, 0 < p.trip i
  · obtain ⟨i, hi⟩ := ht
    exact Or.inl ⟨i, p.meldable_subTriplet hp hi⟩
  by_cases hs : ∃ s, 0 < p.seq s
  · obtain ⟨s, hs⟩ := hs
    exact Or.inr ⟨s, p.meldable_subSequence hp hs⟩
  exfalso
  apply hne
  push Not at ht hs
  have ht' : p.trip = 0 := funext fun i ↦ le_antisymm (ht i) (hp.2 i)
  have hs' : p.seq = 0 := funext fun i ↦ le_antisymm (hs i) (hp.1 i)
  funext i
  simp [MeldPlacement.hand, ht', hs']

/-- To prove minimality it suffices to rule out removal of any single meld. -/
public theorem FullSidedWait.minimal_of_no_single_meld (h : FullSidedWait c m)
    (ht : ∀ i m', ¬ FullSidedWait (c - Hand.triplet i) m')
    (hs : ∀ s m', ¬ FullSidedWait (c - sequence s) m') : MinimalFullSidedWait c m := by
  refine ⟨h, fun _ _ hd hw ↦ ?_⟩
  by_contra hne
  obtain ⟨i, hi⟩ | ⟨s, hi⟩ := hd.exists_removable_meld hne
  · obtain ⟨m', hm'⟩ := hw.add_meldable hi
    apply ht i m'
    convert hm' using 1
    abel
  · obtain ⟨m', hm'⟩ := hw.add_meldable hi
    apply hs s m'
    convert hm' using 1
    abel

/-- Removing one triplet from a rank of multiplicity at least nine preserves
full-sidedness, since a canonical winning decomposition always uses that triplet. -/
public theorem FullSidedWait.remove_triplet_of_nine_le (h : FullSidedWait c m) {k : Rank n}
    (hk : 9 ≤ c k) : ∃ m', FullSidedWait (c - Hand.triplet k) m' := by
  have hn : 0 < n := by
    have := k.isLt
    omega
  refine exists_fullSidedWait_of_draws hn (fun r ↦ ?_) (fun i ↦ ?_)
  · have hr := h.nonneg r
    by_cases he : r = k
    · subst r
      simp only [Pi.zero_apply, Pi.sub_apply, Hand.triplet_apply, ite_true]
      omega
    · simpa only [Pi.zero_apply, Pi.sub_apply, Hand.triplet_apply, he, ite_false, sub_zero] using hr
  · obtain ⟨j, hj⟩ := h.draw i
    obtain ⟨p, hp, hpc⟩ : Meldable (c + Hand.tile i - Hand.pair j) := hj
    let q := p.normalize
    have hq : q.Nonneg := MeldPlacement.normalize_nonneg hp
    have hqc : q.hand = c + Hand.tile i - Hand.pair j := p.hand_normalize.trans hpc
    have hcanon : q.Canonical := p.normalize_canonical
    have hb (k : ℕ) : seqAt q.seq k < 3 := (hcanon.seqAt_bounds k).2
    have hcoord := congrFun hqc k
    rw [q.hand_apply] at hcoord
    have htrip : 0 < q.trip k := by
      simp only [Pi.add_apply, Pi.sub_apply, Hand.tile_apply, Hand.pair_apply] at hcoord
      have h₁ := hb k.number
      have h₂ := hb (k.number - 1)
      have h₃ := hb (k.number - 2)
      split_ifs at hcoord <;> omega
    have hsub := q.meldable_subTriplet hq htrip
    rw [hqc] at hsub
    refine ⟨j, ?_⟩
    unfold DrawPair
    convert hsub using 1
    abel

/-- A minimal full-sided wait uses at most eight tiles of any one rank. -/
public theorem MinimalFullSidedWait.multiplicity_le_eight (h : MinimalFullSidedWait c m)
    (k : Rank n) : c k ≤ 8 := by
  by_contra! hk
  obtain ⟨m', hm'⟩ := h.wait.remove_triplet_of_nine_le (by omega : 9 ≤ c k)
  have hz := h.minimal (Meldable.triplet k) hm'
  have he := congrFun hz k
  simp at he

private theorem MinimalFullSidedWait.meldCount_lt (h : MinimalFullSidedWait c m) : m < 8 * n := by
  have hle : c.size ≤ 8 * (3 * (n : ℤ)) := by
    calc
      c.size ≤ ∑ _ : Rank n, (8 : ℤ) :=
        Finset.sum_le_sum fun i _ ↦ h.multiplicity_le_eight i
      _ = _ := by simp [mul_comm]
  have := h.wait.size_eq
  omega

/-- At the least possible meld count, every full-sided wait is minimal. -/
public theorem FullSidedWait.minimal_n_plus_one (hn : 0 < n)
    (h : FullSidedWait c (n + 1)) : MinimalFullSidedWait c (n + 1) := by
  refine ⟨h, fun {d m'} hd hw ↦ ?_⟩
  have hmin : n < m' := by
    by_contra! hle
    exact (not_fullSidedWait_of_le hn hle) hw
  have hh := h.size_eq
  have hm := hw.size_eq
  have h0 := hd.size_nonneg
  have hz : d.size = 0 := by
    simp only [Hand.size_sub, hh] at hm
    omega
  funext i
  have hle : d i ≤ d.size :=
    Finset.single_le_sum (fun j _ ↦ hd.nonneg j) (Finset.mem_univ i)
  rw [hz] at hle
  exact le_antisymm hle (hd.nonneg i)

/-- The minimal full-sided waits in order one are the six smallest waits. -/
public theorem minimalFullSidedWait_order_one_iff {c : Hand 1} :
    MinimalFullSidedWait c m ↔ m = 2 ∧ ∃ p b, c = orderOneWait p b := by
  constructor
  · intro h
    obtain ⟨p, b, hd⟩ := h.wait.orderOne_reduction
    have hw : FullSidedWait (c - (c - orderOneWait p b)) 2 := by
      simpa using fullSidedWait_orderOneWait p b
    have he := sub_eq_zero.mp (h.minimal hd hw)
    refine ⟨?_, p, b, he⟩
    have hc := h.wait.size_eq
    have hb := (fullSidedWait_orderOneWait p b).size_eq
    rw [← he] at hb
    omega
  · rintro ⟨rfl, p, b, rfl⟩
    exact (fullSidedWait_orderOneWait p b).minimal_n_plus_one (by decide)

private def firstRank (n : ℕ) (hn : 0 < n) : Rank n := ⟨0, by omega⟩

/-- The order-`n` hand with three copies of rank one and two of each other rank. -/
@[expose] public def doubledRanksWait (n : ℕ) : Hand n :=
  fun i ↦ if i.val = 0 then 3 else 2

private theorem doubledRanksWait_eq (n : ℕ) (hn : 0 < n) :
    doubledRanksWait n = Hand.allRanks n + Hand.allRanks n + Hand.tile (firstRank n hn) := by
  funext i
  by_cases hi : i.val = 0
  · have he : i = firstRank n hn := Fin.ext hi
    simp [doubledRanksWait, he, firstRank]
  · have he : i ≠ firstRank n hn := fun h ↦ hi (congrArg Fin.val h)
    simp [doubledRanksWait, hi, he]

private theorem allRanks_size (n : ℕ) : (Hand.allRanks n).size = 3 * (n : ℤ) := by
  simp [Hand.size]

private theorem allRanks_classSize (n : ℕ) (r : Fin 3) :
    (Hand.allRanks n).classSize r = n := by
  obtain ⟨σ, _, hσ⟩ := sequentiallyMeldable_allRanks n
  have hsize := congrArg Hand.size hσ
  have hclass := congrArg (fun c : Hand n ↦ c.classSize r) hσ
  rw [sequenceHand_size, allRanks_size] at hsize
  rw [sequenceHand_classSize] at hclass
  omega

private theorem firstRank_residue (n : ℕ) (hn : 0 < n) :
    (firstRank n hn).residue = 1 := by
  apply Fin.ext
  rfl

private theorem doubledRanksWait_classSize (n : ℕ) (hn : 0 < n) (r : Fin 3) :
    (doubledRanksWait n).classSize r = 2 * (n : ℤ) + (if r = 1 then 1 else 0) := by
  rw [doubledRanksWait_eq n hn]
  simp only [Hand.classSize_add, allRanks_classSize, Hand.classSize_tile, firstRank_residue]
  by_cases hr : r = 1
  · simp [hr, two_mul]
  · simp [hr, Ne.symm hr, two_mul]

private theorem doubledRanksWait_draw_fixed (hn : 0 < n) {i : Rank n}
    (hi : i.residue = 1) : DrawPair (doubledRanksWait n) i (firstRank n hn) := by
  let k := i.number
  have hk1 : 0 < k := i.number_pos
  have hk2 : k ≤ 3 * n := i.number_le
  have hk3 : k % 3 = 1 := Fin.ext_iff.mp hi
  let left := Hand.rankInterval n 2 (k - 1)
  let right := Hand.rankInterval n k (3 * n + 1 - k)
  have hl : Meldable left :=
    (sequentiallyMeldable_rankInterval (by decide) (by omega)
      (by omega)).meldable
  have hr : Meldable right :=
    (sequentiallyMeldable_rankInterval hk1 (by omega) (by omega)).meldable
  have he : doubledRanksWait n + Hand.tile i - Hand.pair (firstRank n hn) =
      Hand.allRanks n + left + right := by
    funext j
    have hj1 := j.number_pos
    have hj2 := j.number_le
    have hfirst : j = firstRank n hn ↔ j.number = 1 := by
      simp [Fin.ext_iff, firstRank, Rank.number]
    have hii : j = i ↔ j.number = k := Rank.number_injective.eq_iff.symm
    rw [doubledRanksWait_eq n hn]
    simp only [left, right, Pi.add_apply, Pi.sub_apply, Hand.allRanks_apply,
      Hand.rankInterval_apply, Hand.tile_apply, Hand.pair_apply, hfirst, hii]
    split_ifs <;> omega
  rw [DrawPair, he]
  exact ((sequentiallyMeldable_allRanks n).meldable.add hl).add hr

private theorem doubledRanksWait_draw_other (hn : 0 < n) {i q : Rank n} {a : ℕ}
    (ha : a < n)
    (hiq : (i.number = 3 * a + 2 ∧ q.number = 3 * a + 3) ∨
      (i.number = 3 * a + 3 ∧ q.number = 3 * a + 2)) :
    DrawPair (doubledRanksWait n) i q := by
  let left := Hand.rankInterval n 2 (3 * a)
  let right := Hand.rankInterval n (3 * a + 4) (3 * (n - a - 1))
  have hl : Meldable left :=
    (sequentiallyMeldable_rankInterval (by decide) (by omega) (dvd_mul_right 3 a)).meldable
  have hr : Meldable right :=
    (sequentiallyMeldable_rankInterval (by omega) (by omega)
      (dvd_mul_right 3 (n - a - 1))).meldable
  have he : doubledRanksWait n + Hand.tile i - Hand.pair q =
      Hand.triplet (firstRank n hn) + Hand.triplet i + (left + right) + (left + right) := by
    funext j
    have hj1 := j.number_pos
    have hj2 := j.number_le
    have hfirst : j = firstRank n hn ↔ j.number = 1 := by
      simp [Fin.ext_iff, firstRank, Rank.number]
    rw [doubledRanksWait_eq n hn]
    simp only [left, right, Pi.add_apply, Pi.sub_apply, Hand.allRanks_apply,
      Hand.rankInterval_apply, Hand.tile_apply, Hand.pair_apply, Hand.triplet_apply, hfirst,
      ← Rank.number_injective.eq_iff]
    rcases hiq with ⟨hi, hq⟩ | ⟨hi, hq⟩ <;> simp only [hi, hq] <;> split_ifs <;> omega
  rw [DrawPair, he]
  have hrest := hl.add hr
  exact (((Meldable.triplet (firstRank n hn)).add (Meldable.triplet i)).add hrest).add hrest

private theorem doubledRanksWait_draw_interchanging (hn : 0 < n) {i : Rank n}
    (hi : i.residue ≠ 1) :
    ∃ q, q.residue ≠ i.residue ∧ q.residue ≠ 1 ∧ DrawPair (doubledRanksWait n) i q := by
  let a := i.val / 3
  have hil := i.isLt
  have ha : a < n := by dsimp [a]; omega
  have himod : i.number % 3 ≠ 1 := by
    simpa [Fin.ext_iff, Rank.residue] using hi
  by_cases hi2 : i.number = 3 * a + 2
  · let q : Rank n := ⟨3 * a + 2, by omega⟩
    have hq : q.number = 3 * a + 3 := rfl
    refine ⟨q, ?_, ?_, doubledRanksWait_draw_other hn ha (Or.inl ⟨hi2, hq⟩)⟩
    · intro he
      have hv := congrArg Fin.val he
      simp only [Rank.residue, hi2, hq] at hv
      omega
    · intro he
      have hv := congrArg Fin.val he
      simp only [Rank.residue, hq, Fin.val_one] at hv
      omega
  · have hi3 : i.number = 3 * a + 3 := by
      simp only [a, Rank.number] at hi2 himod ⊢
      omega
    let q : Rank n := ⟨3 * a + 1, by omega⟩
    have hq : q.number = 3 * a + 2 := by simp [q, Rank.number, Nat.add_assoc]
    refine ⟨q, ?_, ?_, doubledRanksWait_draw_other hn ha (Or.inr ⟨hi3, hq⟩)⟩
    · intro he
      have hv := congrArg Fin.val he
      simp only [Rank.residue, hi3, hq] at hv
      omega
    · intro he
      have hv := congrArg Fin.val he
      simp only [Rank.residue, hq, Fin.val_one] at hv
      omega

/-- The hand `(3,2,…,2)` is a full-sided wait with `2n` melds. -/
public theorem fullSidedWait_doubledRanksWait (hn : 0 < n) :
    FullSidedWait (doubledRanksWait n) (2 * n) := by
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · simp only [doubledRanksWait, Pi.zero_apply]
    split
    · exact (by decide : (0 : ℤ) ≤ 3)
    · exact (by decide : (0 : ℤ) ≤ 2)
  · rw [doubledRanksWait_eq n hn]
    simp only [Hand.size_add, Hand.size_tile, allRanks_size, Int.natCast_mul]
    omega
  · by_cases hi : i.residue = 1
    · exact ⟨_, doubledRanksWait_draw_fixed hn hi⟩
    · obtain ⟨q, _, _, hq⟩ := doubledRanksWait_draw_interchanging hn hi
      exact ⟨q, hq⟩

private theorem Meldable.classSize_le_of_multiplicity_le_two {d : Hand n}
    (hd : Meldable d) {r s : Fin 3} (h : ∀ i, i.residue = r → d i ≤ 2) :
    d.classSize r ≤ d.classSize s := by
  obtain ⟨p, hp, rfl⟩ := hd
  have hz : (∑ i ∈ Finset.univ.filter (fun i : Rank n ↦ i.residue = r), p.trip i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have he := h i (Finset.mem_filter.mp hi).2
    rw [p.hand_apply] at he
    have h₁ := seqAt_nonneg hp.1 i.number
    have h₂ := seqAt_nonneg hp.1 (i.number - 1)
    have h₃ := seqAt_nonneg hp.1 (i.number - 2)
    have ht := hp.2 i
    change 0 ≤ p.trip i at ht
    omega
  rw [p.classSize_hand, p.classSize_hand, hz]
  have hs : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Rank n ↦ i.residue = s), p.trip i :=
    Finset.sum_nonneg fun i _ ↦ hp.2 i
  omega

private theorem DrawPair.add_meldable {c d : Hand n} {i j : Rank n}
    (h : DrawPair c i j) (hd : Meldable d) : DrawPair (c + d) i j := by
  unfold DrawPair at h ⊢
  convert h.add hd using 1
  abel

private theorem doubledRanksWait_not_remove_triplet (hn : 0 < n)
    (k : Rank n) (m' : ℕ) : ¬ FullSidedWait (doubledRanksWait n - Hand.triplet k) m' := by
  intro h
  by_cases hk : k.val = 0
  · let i := firstRank n hn
    have hki : k = i := Fin.ext hk
    subst k
    have hi : i.residue = 1 := firstRank_residue n hn
    obtain ⟨q, hq⟩ := h.draw i
    have hq' := hq.add_meldable (Meldable.triplet i)
    rw [sub_add_cancel] at hq'
    have hdiag := doubledRanksWait_draw_fixed hn hi
    have hqres : q.residue = 1 := hq'.residue_eq.trans (hdiag.residue_eq.symm.trans hi)
    let d := doubledRanksWait n - Hand.triplet i + Hand.tile i - Hand.pair q
    have hd : Meldable d := hq
    have hle : d.classSize 0 ≤ d.classSize 1 :=
      hd.classSize_le_of_multiplicity_le_two (fun j hj ↦ by
        have hji : j ≠ i := fun he ↦ by simp [he, hi] at hj
        have hjq : j ≠ q := fun he ↦ by simp [he, hqres] at hj
        have hj0 : j.val ≠ 0 := fun he ↦ hji (Fin.ext he)
        simp [d, hji, hjq, doubledRanksWait, hj0])
    simp [d, doubledRanksWait_classSize n hn, hi, hqres] at hle
    omega
  · have he := h.nonneg k
    simp [doubledRanksWait, hk] at he

private theorem exists_interchanging_rank (s : SeqStart n) :
    ∃ i : Rank n, i.residue ≠ 1 ∧ sequence s i = 1 := by
  let i := seqRank s 0
  by_cases hi : i.residue = 1
  · let j := seqRank s 1
    refine ⟨j, ?_, ?_⟩
    · intro hj
      have hi' : (s.val + 1) % 3 = 1 := congrArg Fin.val hi
      have hj' : (s.val + 2) % 3 = 1 := congrArg Fin.val hj
      omega
    · simp [j, seqRank]
  · exact ⟨i, hi, by simp [i, seqRank]⟩

private theorem doubledRanksWait_not_remove_sequence (hn : 0 < n)
    (s : SeqStart n) (m' : ℕ) : ¬ FullSidedWait (doubledRanksWait n - sequence s) m' := by
  intro h
  obtain ⟨i, hires, hi⟩ := exists_interchanging_rank s
  obtain ⟨q, hq, hq1, hiq⟩ := doubledRanksWait_draw_interchanging hn hires
  obtain ⟨q', hq'⟩ := h.draw i
  have hq'' := hq'.add_meldable (meldable_sequence s)
  rw [sub_add_cancel] at hq''
  have hqres : q'.residue = q.residue := hq''.residue_eq.trans hiq.residue_eq.symm
  have hqi : q'.residue ≠ i.residue := hqres.symm ▸ hq
  have hq1' : q'.residue ≠ 1 := hqres.symm ▸ hq1
  let d := doubledRanksWait n - sequence s + Hand.tile i - Hand.pair q'
  have hd : Meldable d := hq'
  have hle : d.classSize i.residue ≤ d.classSize q'.residue :=
    hd.classSize_le_of_multiplicity_le_two (fun j hj ↦ by
      have hj0 : j.val ≠ 0 := by
        intro hj0
        have he : j = firstRank n hn := Fin.ext hj0
        exact hires (hj.symm.trans (he ▸ firstRank_residue n hn))
      have hjq : j ≠ q' := fun he ↦ hqi (he ▸ hj)
      by_cases hji : j = i
      · subst j
        simp only [d, Pi.add_apply, Pi.sub_apply, doubledRanksWait, Hand.tile_apply,
          Hand.pair_apply, hj0, hjq, hi, ite_false, ite_true]
        omega
      · simp only [d, Pi.add_apply, Pi.sub_apply, doubledRanksWait, Hand.tile_apply,
          Hand.pair_apply, hj0, hjq, hji, ite_false]
        rw [sequence_apply]
        split <;> omega)
  simp [d, doubledRanksWait_classSize n hn, hires, hq1', hqi, Ne.symm hqi] at hle
  omega

/-- The hand `(3,2,…,2)` is minimal. -/
public theorem minimalFullSidedWait_doubledRanksWait (hn : 0 < n) :
    MinimalFullSidedWait (doubledRanksWait n) (2 * n) :=
  (fullSidedWait_doubledRanksWait hn).minimal_of_no_single_meld
    (doubledRanksWait_not_remove_triplet hn) (doubledRanksWait_not_remove_sequence hn)

/-- For every positive order there is a largest meld count for minimal
full-sided waits, and it lies between `2n` and `8n - 1`. -/
public theorem exists_maximal_minimal_meldCount (hn : 0 < n) :
    ∃ M, (∃ c : Hand n, MinimalFullSidedWait c M) ∧
      (∀ m (c : Hand n), MinimalFullSidedWait c m → m ≤ M) ∧ 2 * n ≤ M ∧ M < 8 * n := by
  classical
  let P (m : ℕ) := ∃ c : Hand n, MinimalFullSidedWait c m
  let M := Nat.findGreatest P (8 * n - 1)
  have hw : P (2 * n) := ⟨_, minimalFullSidedWait_doubledRanksWait hn⟩
  have hbound : 2 * n ≤ 8 * n - 1 := by omega
  refine ⟨M, Nat.findGreatest_spec hbound hw, fun m c hc ↦ ?_,
    Nat.le_findGreatest hbound hw, ?_⟩
  · have hg := hc.meldCount_lt
    exact Nat.le_findGreatest (by omega) (show P m from ⟨c, hc⟩)
  · have hg : M ≤ 8 * n - 1 := Nat.findGreatest_le _
    omega

end Ninegates
