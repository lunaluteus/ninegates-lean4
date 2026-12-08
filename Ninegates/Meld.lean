/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Meld placements

A sequence is determined by its first rank. A placement gives integer coefficients for every
sequence and triplet. Nonnegative placements witness meldability. The definitions follow the
Meld Placements section of *Beyond Nine Gates* (arXiv:2611.06944).
-/

open scoped BigOperators

namespace Ninegates

variable {n : ℕ}

/-- The possible starting ranks for a sequence of three consecutive tiles. -/
public abbrev SeqStart (n : ℕ) := Fin (3 * n - 2)

/-- A sequence coefficient indexed by the paper's one-based ranks and extended by zero. -/
@[expose] public def seqAt (σ : SeqStart n → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => if h : k < 3 * n - 2 then σ ⟨k, h⟩ else 0

@[simp] public theorem seqAt_zero (σ : SeqStart n → ℤ) : seqAt σ 0 = 0 := rfl

@[simp] public theorem seqAt_start (σ : SeqStart n → ℤ) (i : SeqStart n) :
    seqAt σ (i.val + 1) = σ i := by
  simp [seqAt, i.isLt]

public theorem seqAt_eq_zero_of_lt (σ : SeqStart n → ℤ) {k : ℕ} (h : 3 * n - 2 < k) :
    seqAt σ k = 0 := by
  cases k with
  | zero => simp
  | succ k => simp [seqAt, show ¬ k < 3 * n - 2 by omega]

public theorem seqAt_nonneg {σ : SeqStart n → ℤ} (h : 0 ≤ σ) (k : ℕ) :
    0 ≤ seqAt σ k := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [seqAt]
    split
    · exact h _
    · rfl

@[simp] public theorem seqAt_add (σ τ : SeqStart n → ℤ) (k : ℕ) :
    seqAt (σ + τ) k = seqAt σ k + seqAt τ k := by
  cases k with
  | zero => simp
  | succ k => by_cases h : k < 3 * n - 2 <;> simp [seqAt, h]

@[simp] public theorem seqAt_sub (σ τ : SeqStart n → ℤ) (k : ℕ) :
    seqAt (σ - τ) k = seqAt σ k - seqAt τ k := by
  cases k with
  | zero => simp
  | succ k => by_cases h : k < 3 * n - 2 <;> simp [seqAt, h]

/-- The rank at a specified position within a sequence. -/
@[expose] public def seqRank (i : SeqStart n) (j : Fin 3) : Rank n :=
  ⟨i.val + j.val, by omega⟩

/-- The three tiles beginning at the given sequence start. -/
@[expose] public def sequence (i : SeqStart n) : Hand n :=
  ∑ j : Fin 3, Hand.tile (seqRank i j)

public theorem seqRank_eq_iff {i : SeqStart n} {j : Fin 3} {r : Rank n} :
    seqRank i j = r ↔ i.val + j.val = r.val :=
  Fin.ext_iff

/-- A sequence contributes one tile to each of its three consecutive ranks. -/
@[simp] public theorem sequence_apply (s : SeqStart n) (r : Rank n) :
    sequence s r = if s.val ≤ r.val ∧ r.val < s.val + 3 then 1 else 0 := by
  have h (j : Fin 3) : r = seqRank s j ↔ r.val = s.val + j.val := Fin.ext_iff
  simp only [sequence, Finset.sum_apply, Hand.tile_apply, h, Fin.sum_univ_three]
  split_ifs <;> first | rfl | omega

@[simp] public theorem size_sequence (i : SeqStart n) : (sequence i).size = 3 := by
  simp [sequence, Fin.sum_univ_three]

@[simp] public theorem classSize_sequence (i : SeqStart n) (r : Fin 3) :
    (sequence i).classSize r = 1 := by
  have hr := r.isLt
  simp only [sequence, Fin.sum_univ_three, Hand.classSize_add, Hand.classSize_tile,
    Fin.ext_iff, Rank.residue, Rank.number, seqRank]
  split_ifs <;> omega

/-- The virtual hand contributed by a vector of sequence coefficients. -/
@[expose] public def sequenceHand (σ : SeqStart n → ℤ) : Hand n :=
  ∑ i, σ i • sequence i

private theorem sum_seqRank (σ : SeqStart n → ℤ) (r : Rank n) (j : Fin 3) :
    (∑ i, σ i * Hand.tile (seqRank i j) r) = seqAt σ (r.number - j.val) := by
  by_cases h : j.val ≤ r.val ∧ r.val - j.val < 3 * n - 2
  · let i : SeqStart n := ⟨r.val - j.val, h.2⟩
    have hir : seqRank i j = r := seqRank_eq_iff.mpr (by dsimp [i]; omega)
    rw [Finset.sum_eq_single i]
    · have hi : r.number - j.val = i.val + 1 := by
        simp only [Rank.number, i]
        omega
      simp [hi, hir, Hand.tile]
    · intro a _ hai
      have har : seqRank a j ≠ r := by
        intro ha
        apply hai
        apply Fin.ext
        have he := seqRank_eq_iff.mp ha
        dsimp [i]
        omega
      simp [Hand.tile, Ne.symm har]
    · simp
  · have hz : r.number - j.val = 0 ∨ 3 * n - 2 < r.number - j.val := by
      simp only [Rank.number]
      omega
    rw [Finset.sum_eq_zero]
    · rcases hz with hz | hz
      · simp [hz]
      · rw [seqAt_eq_zero_of_lt σ hz]
    · intro a _
      have har : seqRank a j ≠ r := by
        intro ha
        have he := seqRank_eq_iff.mp ha
        omega
      simp [Hand.tile, Ne.symm har]

/-- A rank receives one tile from each sequence through that rank. -/
public theorem sequenceHand_apply (σ : SeqStart n → ℤ) (i : Rank n) :
    sequenceHand σ i = seqAt σ i.number + seqAt σ (i.number - 1) +
      seqAt σ (i.number - 2) := by
  simp only [sequenceHand, sequence, Finset.sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_seqRank, Fin.sum_univ_three]
  rfl

@[simp] public theorem sequenceHand_zero : sequenceHand (0 : SeqStart n → ℤ) = 0 := by
  simp [sequenceHand]

@[simp] public theorem sequenceHand_add (σ τ : SeqStart n → ℤ) :
    sequenceHand (σ + τ) = sequenceHand σ + sequenceHand τ := by
  funext i
  simp only [sequenceHand_apply, seqAt_add, Pi.add_apply]
  ring

@[simp] public theorem sequenceHand_sub (σ τ : SeqStart n → ℤ) :
    sequenceHand (σ - τ) = sequenceHand σ - sequenceHand τ := by
  funext i
  simp only [sequenceHand_apply, seqAt_sub, Pi.sub_apply]
  ring

public theorem sequenceHand_nonneg {σ : SeqStart n → ℤ} (h : 0 ≤ σ) :
    0 ≤ sequenceHand σ := fun i => by
  rw [sequenceHand_apply]
  exact add_nonneg (add_nonneg (seqAt_nonneg h _) (seqAt_nonneg h _)) (seqAt_nonneg h _)

@[simp] public theorem sequenceHand_size (σ : SeqStart n → ℤ) :
    (sequenceHand σ).size = 3 * ∑ i, σ i := by
  simp only [Hand.size, sequenceHand, Finset.sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.mul_sum]
    change σ i * (sequence i).size = 3 * σ i
    simp [mul_comm]

@[simp] public theorem sequenceHand_classSize (σ : SeqStart n → ℤ) (r : Fin 3) :
    (sequenceHand σ).classSize r = ∑ i, σ i := by
  simp only [Hand.classSize, sequenceHand, Finset.sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.mul_sum]
    change σ i * (sequence i).classSize r = σ i
    simp

/-- A virtual meld placement has a sequence coefficient for each start and a triplet coefficient
for each rank. -/
@[ext] public structure MeldPlacement (n : ℕ) where
  /-- Number of sequences beginning at each possible start. -/
  seq : SeqStart n → ℤ
  /-- Number of triplets at each rank. -/
  trip : Rank n → ℤ

namespace MeldPlacement

/-- The virtual hand encoded by a placement. -/
@[expose] public def hand (p : MeldPlacement n) : Hand n :=
  fun i => sequenceHand p.seq i + 3 * p.trip i

/-- All sequence and triplet coefficients are nonnegative. -/
@[expose] public def Nonneg (p : MeldPlacement n) : Prop :=
  0 ≤ p.seq ∧ 0 ≤ p.trip

public theorem hand_apply (p : MeldPlacement n) (i : Rank n) :
    p.hand i = seqAt p.seq i.number + seqAt p.seq (i.number - 1) +
      seqAt p.seq (i.number - 2) + 3 * p.trip i := by
  simp [hand, sequenceHand_apply]

public theorem hand_nonneg {p : MeldPlacement n} (h : p.Nonneg) : 0 ≤ p.hand := by
  intro i
  have hseq := sequenceHand_nonneg h.1 i
  have htrip := h.2 i
  simp only [Pi.zero_apply, hand] at hseq htrip ⊢
  omega

@[simp] public theorem size_hand (p : MeldPlacement n) :
    p.hand.size = 3 * ((∑ i, p.seq i) + ∑ i, p.trip i) := by
  calc
    _ = (sequenceHand p.seq).size + 3 * ∑ i, p.trip i := by
      simp [Hand.size, hand, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by simp [mul_add]

@[simp] public theorem classSize_hand (p : MeldPlacement n) (r : Fin 3) :
    p.hand.classSize r = (∑ i, p.seq i) +
      3 * ∑ i ∈ Finset.univ.filter (fun i : Rank n => i.residue = r), p.trip i := by
  calc
    _ = (sequenceHand p.seq).classSize r +
        3 * ∑ i ∈ Finset.univ.filter (fun i : Rank n => i.residue = r), p.trip i := by
      simp [Hand.classSize, hand, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by simp

/-- The number of sequences is bounded by the size of every residue class. -/
public theorem sum_seq_le_classSize {p : MeldPlacement n}
    (hp : p.Nonneg) (r : Fin 3) : (∑ i, p.seq i) ≤ p.hand.classSize r := by
  have ht : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Rank n ↦ i.residue = r), p.trip i :=
    Finset.sum_nonneg fun i _ ↦ hp.2 i
  rw [p.classSize_hand]
  omega

/-- A larger class than the number of sequences must contain a triplet. -/
public theorem exists_triplet_of_lt_classSize {p : MeldPlacement n}
    {r : Fin 3} (hr : (∑ i, p.seq i) < p.hand.classSize r) :
    ∃ i, i.residue = r ∧ 0 < p.trip i := by
  by_contra hn
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Rank n ↦ i.residue = r), p.trip i) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ le_of_not_gt fun ht ↦ hn ⟨i, (Finset.mem_filter.mp hi).2, ht⟩
  rw [p.classSize_hand] at hr
  omega

/-- A represented triplet contributes at least three tiles at its rank. -/
public theorem three_le_of_trip {p : MeldPlacement n} {i : Rank n}
    (hp : p.Nonneg) (hi : 0 < p.trip i) : 3 ≤ p.hand i := by
  have hs := sequenceHand_nonneg hp.1 i
  simp [MeldPlacement.hand] at *
  omega

/-- A rank with fewer than three tiles has no triplet in a nonnegative placement. -/
public theorem trip_eq_zero_of_hand_lt {P : MeldPlacement n} (h : P.Nonneg)
    {i : Rank n} (hi : P.hand i < 3) : P.trip i = 0 := by
  have ht : 0 ≤ P.trip i := h.2 i
  by_contra hpos
  exact (not_le_of_gt hi) (P.three_le_of_trip h (by omega))

/-- Without triplets in a class, its size equals the number of sequences. -/
public theorem sum_seq_eq_classSize_of_no_trip {P : MeldPlacement n}
    {r : Fin 3} (h : ∀ i, i.residue = r → P.trip i = 0) :
    ∑ i, P.seq i = P.hand.classSize r := by
  rw [P.classSize_hand]
  have hs : (∑ i ∈ Finset.univ.filter (fun i : Rank n ↦ i.residue = r), P.trip i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ h i (Finset.mem_filter.mp hi).2
  simp [hs]

/-- Remove one triplet from a placement. -/
@[expose] public def subTriplet (p : MeldPlacement n) (i : Rank n) : MeldPlacement n :=
  ⟨p.seq, p.trip - Hand.tile i⟩

@[simp] public theorem hand_subTriplet (p : MeldPlacement n) (i : Rank n) :
    (p.subTriplet i).hand = p.hand - Hand.triplet i := by
  ext j
  by_cases h : j = i
  · simp [subTriplet, hand, h]
    ring
  · simp [subTriplet, hand, h]

public theorem nonneg_subTriplet {p : MeldPlacement n} (hp : p.Nonneg) {i : Rank n}
    (hi : 0 < p.trip i) : (p.subTriplet i).Nonneg := by
  refine ⟨hp.1, fun j => ?_⟩
  have hj := hp.2 j
  by_cases h : j = i
  · subst j
    simp [subTriplet]
    omega
  · simpa [subTriplet, h] using hj

end MeldPlacement

/-- A virtual hand is sequentially meldable over the integers when it has a sequence placement. -/
@[expose] public def VirtuallySequentiallyMeldable (c : Hand n) : Prop :=
  ∃ σ, sequenceHand σ = c

/-- A hand is sequentially meldable when it has a nonnegative sequence placement. -/
@[expose] public def SequentiallyMeldable (c : Hand n) : Prop :=
  ∃ σ, 0 ≤ σ ∧ sequenceHand σ = c

/-- A virtual hand is triplet meldable when all its coordinates are divisible by three. -/
@[expose] public def VirtuallyTripletMeldable (c : Hand n) : Prop :=
  ∃ τ : Rank n → ℤ, ∀ i, c i = 3 * τ i

/-- A hand is triplet meldable when it has a nonnegative triplet placement. -/
@[expose] public def TripletMeldable (c : Hand n) : Prop :=
  ∃ τ : Rank n → ℤ, 0 ≤ τ ∧ ∀ i, c i = 3 * τ i

public theorem tripletMeldable_iff {c : Hand n} :
    TripletMeldable c ↔ 0 ≤ c ∧ VirtuallyTripletMeldable c := by
  constructor
  · rintro ⟨τ, hτ, he⟩
    refine ⟨fun i => ?_, τ, he⟩
    have h := hτ i
    simp only [Pi.zero_apply, he] at h ⊢
    omega
  · rintro ⟨hc, τ, he⟩
    refine ⟨τ, fun i => ?_, he⟩
    have h := hc i
    simp only [Pi.zero_apply, he] at h ⊢
    omega

/-- A virtual hand has an integer meld placement. -/
@[expose] public def VirtuallyMeldable (c : Hand n) : Prop :=
  ∃ p : MeldPlacement n, p.hand = c

/-- A hand has a nonnegative meld placement. -/
@[expose] public def Meldable (c : Hand n) : Prop :=
  ∃ p : MeldPlacement n, p.Nonneg ∧ p.hand = c

public theorem SequentiallyMeldable.meldable {c : Hand n} :
    SequentiallyMeldable c → Meldable c := by
  rintro ⟨σ, hσ, rfl⟩
  refine ⟨⟨σ, 0⟩, ⟨hσ, le_rfl⟩, ?_⟩
  ext i
  simp [MeldPlacement.hand]

/-- Adding sequentially meldable hands preserves sequential meldability. -/
public theorem SequentiallyMeldable.add {a b : Hand n} (ha : SequentiallyMeldable a)
    (hb : SequentiallyMeldable b) : SequentiallyMeldable (a + b) := by
  obtain ⟨σ, hσ, rfl⟩ := ha
  obtain ⟨τ, hτ, rfl⟩ := hb
  exact ⟨σ + τ, fun i => add_nonneg (hσ i) (hτ i), sequenceHand_add σ τ⟩

public theorem Meldable.nonneg {c : Hand n} :
    Meldable c → 0 ≤ c := by
  rintro ⟨p, hp, rfl⟩
  exact p.hand_nonneg hp

public theorem Meldable.zero : Meldable (0 : Hand n) :=
  ⟨⟨0, 0⟩, ⟨le_rfl, le_rfl⟩, funext fun i => by simp [MeldPlacement.hand]⟩

public theorem Meldable.triplet (i : Rank n) : Meldable (Hand.triplet i) := by
  refine ⟨⟨0, Hand.tile i⟩, ⟨le_rfl, fun j => ?_⟩, ?_⟩
  · by_cases h : j = i <;> simp [h]
  · ext j
    by_cases h : j = i <;> simp [MeldPlacement.hand, h]

public theorem MeldPlacement.meldable_subTriplet {p : MeldPlacement n} (hp : p.Nonneg)
    {i : Rank n} (hi : 0 < p.trip i) : Meldable (p.hand - Hand.triplet i) :=
  ⟨p.subTriplet i, p.nonneg_subTriplet hp hi, p.hand_subTriplet i⟩

private theorem sequenceHand_single (s : SeqStart n) :
    sequenceHand (fun j ↦ if j = s then 1 else 0) = sequence s := by
  classical
  simp [sequenceHand, ite_smul, Finset.sum_ite_eq']

/-- Removing a sequence present in a nonnegative placement leaves a meldable hand. -/
public theorem MeldPlacement.meldable_subSequence {p : MeldPlacement n} (hp : p.Nonneg)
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

/-- A single sequence is meldable. -/
public theorem meldable_sequence (s : SeqStart n) : Meldable (sequence s) := by
  refine SequentiallyMeldable.meldable ⟨fun j ↦ if j = s then 1 else 0, ?_,
    sequenceHand_single s⟩
  intro j
  by_cases h : j = s <;> simp [h]

/-- A nonzero meldable hand admits removal of a triplet or a sequence. -/
public theorem Meldable.exists_removable_meld {d : Hand n} (hd : Meldable d) (hne : d ≠ 0) :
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
  have ht' : p.trip = 0 := funext fun i ↦
    le_antisymm (le_of_not_gt fun hi ↦ ht ⟨i, hi⟩) (hp.2 i)
  have hs' : p.seq = 0 := funext fun i ↦
    le_antisymm (le_of_not_gt fun hi ↦ hs ⟨i, hi⟩) (hp.1 i)
  funext i
  simp [MeldPlacement.hand, ht', hs']

public theorem Meldable.size_dvd {c : Hand n} (hc : Meldable c) : 3 ∣ c.size := by
  obtain ⟨p, _, rfl⟩ := hc
  rw [p.size_hand]
  exact dvd_mul_right _ _

public theorem Meldable.size_nonneg {c : Hand n} (hc : Meldable c) : 0 ≤ c.size :=
  Finset.sum_nonneg fun i _ => hc.nonneg i

public theorem Meldable.add {c d : Hand n} (hc : Meldable c) (hd : Meldable d) :
    Meldable (c + d) := by
  obtain ⟨p, hp, rfl⟩ := hc
  obtain ⟨q, hq, rfl⟩ := hd
  refine ⟨⟨p.seq + q.seq, p.trip + q.trip⟩, ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2 hq.2⟩, ?_⟩
  ext i
  simp [MeldPlacement.hand]
  ring

end Ninegates
