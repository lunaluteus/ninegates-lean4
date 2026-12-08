/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.Meld
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Sequence coefficients and the triplet-greedy scan

Solving the sequence recurrence over the integers gives a difference of prefix residue counts.
Reducing its coefficients modulo three yields the canonical greedy scan, which decides
meldability. The construction follows the Meldability section of *Beyond Nine Gates*
(arXiv:2611.06944).
-/

open scoped BigOperators

namespace Ninegates

variable {n : ℕ}

private theorem sum_modEq {α : Type*} {s : Finset α} {f g : α → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD 3]) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD 3] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The total size of a virtual hand is the sum of its three class sizes. -/
public theorem Hand.size_eq_classSize (c : Hand n) :
    c.size = c.classSize 0 + c.classSize 1 + c.classSize 2 := by
  simpa only [Hand.size, Hand.classSize, Fin.sum_univ_three] using
    (Finset.sum_fiberwise Finset.univ Rank.residue c).symm

/-- The rank sum reduces modulo three to the weighted sum of the residue class sizes. -/
public theorem Hand.rankSum_modEq_classSize (c : Hand n) :
    c.rankSum ≡ c.classSize 1 + 2 * c.classSize 2 [ZMOD 3] := by
  let weighted (i : Rank n) := (i.residue.val : ℤ) * c i
  have h₁ : c.rankSum ≡ ∑ i, weighted i [ZMOD 3] := by
    apply sum_modEq
    intro i _
    apply Int.ModEq.mul_right
    exact Int.natCast_modEq_iff.mpr (by simp [Nat.ModEq, Rank.residue])
  have h₂ : (∑ i, weighted i) = c.classSize 1 + 2 * c.classSize 2 := by
    rw [← Finset.sum_fiberwise Finset.univ Rank.residue weighted, Fin.sum_univ_three]
    have hf (r : Fin 3) :
        (∑ i ∈ Finset.univ.filter (fun i : Rank n => i.residue = r), weighted i) =
          (r.val : ℤ) * c.classSize r := by
      unfold Hand.classSize
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp [weighted]
      rw [(Finset.mem_filter.mp hi).2]
    rw [hf, hf, hf]
    simp
  rw [h₂] at h₁
  exact h₁

/-- The rank sum also reduces to the difference of the class 1 and class 2 sizes. -/
public theorem Hand.rankSum_modEq_classSize_sub (c : Hand n) :
    c.rankSum ≡ c.classSize 1 - c.classSize 2 [ZMOD 3] := by
  apply c.rankSum_modEq_classSize.trans
  unfold Int.ModEq
  omega

/-- The three class sizes agree modulo three exactly when the size and rank sum vanish modulo
three. -/
public theorem Hand.classSize_modEq_iff (c : Hand n) :
    (c.classSize 0 ≡ c.classSize 1 [ZMOD 3]) ∧
      (c.classSize 1 ≡ c.classSize 2 [ZMOD 3]) ↔ c.size % 3 = 0 ∧ c.rankSum % 3 = 0 := by
  have h := c.rankSum_modEq_classSize_sub
  unfold Int.ModEq at h ⊢
  rw [c.size_eq_classSize]
  omega

/-- The signed size of a residue class in the prefix ending at rank `j`. -/
@[expose] public def prefixClass (c : Hand n) (j r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (j + 1), if k % 3 = r then c.atRank k else 0

private theorem prefixClass_succ (c : Hand n) (j r : ℕ) :
    prefixClass c (j + 1) r =
      prefixClass c j r + if (j + 1) % 3 = r then c.atRank (j + 1) else 0 := by
  simp [prefixClass, Finset.sum_range_succ]

private theorem prefixClass_full (c : Hand n) (j : ℕ) (hj : 3 * n ≤ j) (r : Fin 3) :
    prefixClass c j r.val = c.classSize r := by
  have he : prefixClass c j r.val = prefixClass c (3 * n) r.val := by
    unfold prefixClass
    symm
    apply Finset.sum_subset
    · exact Finset.range_mono (by omega)
    · intro i _ hi
      have h : 3 * n < i := by simp only [Finset.mem_range] at hi; omega
      simp [Hand.atRank_eq_zero_of_lt c h]
  have hr : c.classSize r = ∑ i : Rank n,
      if (i.val + 1) % 3 = r.val then c.atRank (i.val + 1) else 0 := by
    rw [Hand.classSize, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if i.residue = r then c i else 0) =
      if i.number % 3 = r.val then c.atRank i.number else 0
    have hi : i.residue = r ↔ i.number % 3 = r.val := Fin.ext_iff
    simp [hi]
  rw [he, prefixClass, Finset.sum_range_succ', hr]
  rw [Fin.sum_univ_eq_sum_range (fun i => if (i + 1) % 3 = r.val
    then c.atRank (i + 1) else 0)]
  simp

/-- The unrestricted integer coefficient of a sequence beginning at rank `k`.
It is the difference between the prefix counts in the residues of `k` and `k - 1`. -/
@[expose] public def sequenceCoeff (c : Hand n) (k : ℕ) : ℤ :=
  prefixClass c k (k % 3) - prefixClass c k ((k + 2) % 3)

@[simp] public theorem sequenceCoeff_zero (c : Hand n) : sequenceCoeff c 0 = 0 := by
  simp [sequenceCoeff, prefixClass]

private theorem sequenceCoeff_succ (c : Hand n) (j : ℕ) :
    sequenceCoeff c (j + 1) = c.atRank (j + 1) +
      prefixClass c j ((j + 1) % 3) - prefixClass c j (j % 3) := by
  rw [sequenceCoeff, show (j + 1 + 2) % 3 = j % 3 by omega,
    prefixClass_succ c j ((j + 1) % 3), prefixClass_succ c j (j % 3),
    ite_eq_left rfl, ite_eq_right (by omega)]
  ring

/-- The unrestricted sequence coefficients solve the sequence-placement recurrence. -/
public theorem sequenceCoeff_recurrence (c : Hand n) {k : ℕ} (hk : 0 < k) :
    c.atRank k = sequenceCoeff c k + sequenceCoeff c (k - 1) + sequenceCoeff c (k - 2) := by
  rcases k with _ | (_ | j)
  · omega
  · simp [sequenceCoeff_succ, prefixClass]
  · simp only [Nat.add_sub_cancel]
    rw [show j + 1 + 1 - 2 = j by omega, sequenceCoeff_succ c (j + 1),
      sequenceCoeff_succ c j, sequenceCoeff,
      prefixClass_succ c j ((j + 1 + 1) % 3), prefixClass_succ c j ((j + 1) % 3),
      ite_eq_left rfl, ite_eq_right (by omega)]
    ring

/-- The sequence recurrence expands into the difference of two periodic subsequences of tiles. -/
public theorem sequenceCoeff_closed_form (c : Hand n) (j : ℕ) :
    sequenceCoeff c j = ∑ k ∈ Finset.range (j / 3 + 1),
      (c.atRank (j - 3 * k) - c.atRank (j - 3 * k - 1)) := by
  have hstep (i : ℕ) : sequenceCoeff c (i + 3) =
      c.atRank (i + 3) - c.atRank (i + 2) + sequenceCoeff c i := by
    have h₁ := sequenceCoeff_recurrence c (k := i + 3) (by omega)
    have h₂ := sequenceCoeff_recurrence c (k := i + 2) (by omega)
    simp only [show i + 3 - 1 = i + 2 by omega, show i + 3 - 2 = i + 1 by omega,
      show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega] at h₁ h₂
    omega
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < 3
    · have h₁ := sequenceCoeff_recurrence c (k := 1) (by decide)
      have h₂ := sequenceCoeff_recurrence c (k := 2) (by decide)
      have he : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases he with rfl | rfl | rfl <;> simp at h₁ h₂ ⊢ <;> omega
    · let i := j - 3
      have hji : j = i + 3 := by dsimp [i]; omega
      have hdiv : j / 3 = i / 3 + 1 := by omega
      rw [hdiv, Finset.sum_range_succ']
      simp only [mul_zero, Nat.sub_zero]
      have hs : (∑ k ∈ Finset.range (i / 3 + 1),
          (c.atRank (j - 3 * (k + 1)) - c.atRank (j - 3 * (k + 1) - 1))) =
          ∑ k ∈ Finset.range (i / 3 + 1),
            (c.atRank (i - 3 * k) - c.atRank (i - 3 * k - 1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show j - 3 * (k + 1) = i - 3 * k by omega]
      rw [hs, ← ih i (by omega), hji, hstep, show i + 3 - 1 = i + 2 by omega]
      ring

private theorem prefixClass_add (c d : Hand n) (k r : ℕ) :
    prefixClass (c + d) k r = prefixClass c k r + prefixClass d k r := by
  simp only [prefixClass, ← Finset.sum_add_distrib,
    Hand.atRank_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i % 3 = r <;> simp [h]

private theorem prefixClass_sub (c d : Hand n) (k r : ℕ) :
    prefixClass (c - d) k r = prefixClass c k r - prefixClass d k r := by
  simp only [prefixClass, ← Finset.sum_sub_distrib, Hand.atRank_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i % 3 = r <;> simp [h]

@[simp] public theorem sequenceCoeff_add (c d : Hand n) (k : ℕ) :
    sequenceCoeff (c + d) k = sequenceCoeff c k + sequenceCoeff d k := by
  simp only [sequenceCoeff, prefixClass_add]
  ring

@[simp] public theorem sequenceCoeff_sub (c d : Hand n) (k : ℕ) :
    sequenceCoeff (c - d) k = sequenceCoeff c k - sequenceCoeff d k := by
  simp only [sequenceCoeff, prefixClass_sub]
  ring

private theorem prefixClass_tile (i : Rank n) (k r : ℕ) :
    prefixClass (Hand.tile i) k r = if i.number ≤ k ∧ i.number % 3 = r then 1 else 0 := by
  have he : (∑ a ∈ Finset.range (k + 1),
      if a % 3 = r then (Hand.tile i).atRank a else 0) =
      ∑ a ∈ Finset.range (k + 1), if a = i.number then
        if a % 3 = r then (1 : ℤ) else 0
      else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = i.number <;> simp [ha]
  rw [prefixClass, he, Finset.sum_ite_eq']
  by_cases h : i.number % 3 = r <;> simp [h, Nat.lt_succ_iff]

/-- A tile contributes to the recurrence in its own residue with a positive sign, and in the
following residue with a negative sign. -/
public theorem sequenceCoeff_tile (i : Rank n) (k : ℕ) :
    sequenceCoeff (Hand.tile i) k =
      (if i.number ≤ k ∧ i.number % 3 = k % 3 then 1 else 0) -
        (if i.number ≤ k ∧ i.number % 3 = (k + 2) % 3 then 1 else 0) := by
  simp only [sequenceCoeff, prefixClass_tile]

/-- Any solution of the sequence recurrence agrees with the explicit coefficients on the range
where the recurrence is imposed. -/
public theorem eq_sequenceCoeff_of_recurrence (c : Hand n) (σ : ℕ → ℤ) {m : ℕ}
    (hzero : σ 0 = 0)
    (hrec : ∀ k, 0 < k → k ≤ m → c.atRank k = σ k + σ (k - 1) + σ (k - 2)) :
    ∀ k ≤ m, σ k = sequenceCoeff c k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hz : k = 0
    · simp [hz, hzero]
    · have h₁ := ih (k - 1) (by omega) (by omega)
      have h₂ := ih (k - 2) (by omega) (by omega)
      have he := hrec k (by omega) hk
      have hf := sequenceCoeff_recurrence c (k := k) (by omega)
      omega

private theorem sequenceHand_atRank (σ : SeqStart n → ℤ) {k : ℕ} (hk : 0 < k)
    (hkn : k ≤ 3 * n) :
    (sequenceHand σ).atRank k = seqAt σ k + seqAt σ (k - 1) + seqAt σ (k - 2) := by
  let i : Rank n := ⟨k - 1, by omega⟩
  have hi : i.number = k := by simp [Rank.number, i]; omega
  rw [← hi, Hand.atRank_number, sequenceHand_apply]

/-- The sequence recurrence recovers the coefficients of an existing virtual placement. -/
public theorem seqAt_eq_sequenceCoeff_of_sequenceHand_eq {c : Hand n}
    {σ : SeqStart n → ℤ} (h : sequenceHand σ = c) {k : ℕ} (hk : k ≤ 3 * n) :
    seqAt σ k = sequenceCoeff c k := by
  refine eq_sequenceCoeff_of_recurrence c (seqAt σ) (seqAt_zero σ) ?_ k hk
  intro j hj hjn
  rw [← h, sequenceHand_atRank σ hj hjn]

/-- Sequence placements are unique, even over the integers. -/
public theorem sequenceHand_injective : Function.Injective (sequenceHand (n := n)) := by
  intro σ τ h
  funext i
  have hi : i.val + 1 ≤ 3 * n := by omega
  have he := (seqAt_eq_sequenceCoeff_of_sequenceHand_eq h hi).trans
    (seqAt_eq_sequenceCoeff_of_sequenceHand_eq rfl hi).symm
  simpa only [seqAt_start] using he

/-- At the right edge, the unrestricted coefficient at the penultimate rank compares classes 2
and 1. -/
public theorem sequenceCoeff_penultimate (c : Hand n) :
    sequenceCoeff c (3 * n - 1) = c.classSize 2 - c.classSize 1 := by
  by_cases hn : 0 < n
  · unfold sequenceCoeff
    rw [show (3 * n - 1) % 3 = (2 : Fin 3).val by omega,
      show (3 * n - 1 + 2) % 3 = (1 : Fin 3).val by omega]
    have hf (r : Fin 3) (hr : r.val ≠ 0) :
        prefixClass c (3 * n - 1) r.val = c.classSize r := by
      have h := prefixClass_succ c (3 * n - 1) r.val
      rw [show 3 * n - 1 + 1 = 3 * n by omega, prefixClass_full c _ (le_rfl) r,
        ite_eq_right (by omega), add_zero] at h
      exact h.symm
    rw [hf 2 (by decide), hf 1 (by decide)]
  · obtain rfl : n = 0 := by omega
    simp [Hand.classSize]

/-- At the last rank, the unrestricted coefficient compares classes 0 and 2. -/
public theorem sequenceCoeff_last (c : Hand n) :
    sequenceCoeff c (3 * n) = c.classSize 0 - c.classSize 2 := by
  unfold sequenceCoeff
  rw [show (3 * n) % 3 = (0 : Fin 3).val by omega,
    show (3 * n + 2) % 3 = (2 : Fin 3).val by omega,
    prefixClass_full c _ (le_rfl) 0, prefixClass_full c _ (le_rfl) 2]

private theorem seqAt_restrict {s : ℕ → ℤ} (hzero : s 0 = 0)
    (hbound : s (3 * n - 1) = 0 ∧ s (3 * n) = 0) {k : ℕ} (hk : k ≤ 3 * n) :
    seqAt (fun i : SeqStart n => s (i.val + 1)) k = s k := by
  cases k with
  | zero => simp [hzero]
  | succ k =>
    by_cases hi : k < 3 * n - 2
    · simp [seqAt, hi]
    · rw [seqAt, dite_eq_right hi]
      have he : k + 1 = 3 * n - 1 ∨ k + 1 = 3 * n := by omega
      rcases he with he | he <;> simp [he, hbound]

private theorem sequenceHand_coeff {c : Hand n}
    (hbound : sequenceCoeff c (3 * n - 1) = 0 ∧ sequenceCoeff c (3 * n) = 0) :
    sequenceHand (fun i => sequenceCoeff c (i.val + 1)) = c := by
  funext i
  rw [sequenceHand_apply, seqAt_restrict (sequenceCoeff_zero c) hbound i.number_le,
    seqAt_restrict (sequenceCoeff_zero c) hbound (by have := i.number_le; omega),
    seqAt_restrict (sequenceCoeff_zero c) hbound (by have := i.number_le; omega),
    ← sequenceCoeff_recurrence c i.number_pos, Hand.atRank_number]

/-- Virtual sequential meldability is equivalent to equal residue class sizes. -/
public theorem virtuallySequentiallyMeldable_iff (c : Hand n) :
    VirtuallySequentiallyMeldable c ↔
      c.classSize 0 = c.classSize 1 ∧ c.classSize 1 = c.classSize 2 := by
  constructor
  · rintro ⟨σ, rfl⟩
    simp
  · intro h
    refine ⟨fun i => sequenceCoeff c (i.val + 1), sequenceHand_coeff ⟨?_, ?_⟩⟩
    · rw [sequenceCoeff_penultimate]
      omega
    · rw [sequenceCoeff_last]
      omega

/-- Sequential meldability additionally requires nonnegative sequence coefficients. -/
public theorem sequentiallyMeldable_iff (c : Hand n) :
    SequentiallyMeldable c ↔
      (c.classSize 0 = c.classSize 1 ∧ c.classSize 1 = c.classSize 2) ∧
      ∀ i : SeqStart n, 0 ≤ sequenceCoeff c (i.val + 1) := by
  constructor
  · rintro ⟨σ, hσ, he⟩
    refine ⟨(virtuallySequentiallyMeldable_iff c).mp ⟨σ, he⟩, fun i => ?_⟩
    rw [← seqAt_eq_sequenceCoeff_of_sequenceHand_eq he (by omega), seqAt_start σ i]
    exact hσ i
  · rintro ⟨hc, hσ⟩
    obtain ⟨σ, he⟩ := (virtuallySequentiallyMeldable_iff c).mpr hc
    refine ⟨σ, fun i => ?_, he⟩
    rw [← seqAt_start σ i, seqAt_eq_sequenceCoeff_of_sequenceHand_eq he (by omega)]
    exact hσ i

namespace MeldPlacement

/-- A placement is canonical if fewer than three copies of any sequence occur. -/
@[expose] public def Canonical (p : MeldPlacement n) : Prop :=
  ∀ i, 0 ≤ p.seq i ∧ p.seq i < 3

/-- Replace every group of three identical sequences by the corresponding triplets. -/
@[expose] public def normalize (p : MeldPlacement n) : MeldPlacement n :=
  ⟨fun i => p.seq i % 3, fun i => p.trip i + seqAt p.seq i.number / 3 +
    seqAt p.seq (i.number - 1) / 3 + seqAt p.seq (i.number - 2) / 3⟩

@[simp] public theorem normalize_seq (p : MeldPlacement n) (i : SeqStart n) :
    p.normalize.seq i = p.seq i % 3 := rfl

@[simp] public theorem normalize_trip (p : MeldPlacement n) (i : Rank n) :
    p.normalize.trip i = p.trip i + seqAt p.seq i.number / 3 +
      seqAt p.seq (i.number - 1) / 3 + seqAt p.seq (i.number - 2) / 3 := rfl

private theorem seqAt_normalize (p : MeldPlacement n) (k : ℕ) :
    seqAt p.normalize.seq k = seqAt p.seq k % 3 := by
  cases k with
  | zero => simp
  | succ k => by_cases h : k < 3 * n - 2 <;> simp [seqAt, h]

public theorem normalize_canonical (p : MeldPlacement n) : p.normalize.Canonical := by
  intro i
  simp only [normalize_seq]
  omega

@[simp] public theorem hand_normalize (p : MeldPlacement n) : p.normalize.hand = p.hand := by
  funext i
  simp only [hand_apply, normalize_trip, seqAt_normalize]
  omega

public theorem normalize_nonneg {p : MeldPlacement n} (hp : p.Nonneg) : p.normalize.Nonneg := by
  refine ⟨fun i => (p.normalize_canonical i).1, fun i => ?_⟩
  have h₁ := seqAt_nonneg hp.1 i.number
  have h₂ := seqAt_nonneg hp.1 (i.number - 1)
  have h₃ := seqAt_nonneg hp.1 (i.number - 2)
  have ht := hp.2 i
  simp only [Pi.zero_apply] at ht ⊢
  rw [normalize_trip]
  omega

public theorem Canonical.seqAt_bounds {p : MeldPlacement n} (hp : p.Canonical) (k : ℕ) :
    0 ≤ seqAt p.seq k ∧ seqAt p.seq k < 3 := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases h : k < 3 * n - 2
    · simpa [seqAt, h] using hp ⟨k, h⟩
    · simp [seqAt, h]

end MeldPlacement

/-- The triplet-greedy sequence coefficient at a one-based rank, including the two terminal
coefficients. -/
@[expose] public def scanSeq (c : Hand n) (k : ℕ) : ℤ :=
  sequenceCoeff c k % 3

@[simp] public theorem scanSeq_zero (c : Hand n) : scanSeq c 0 = 0 := by
  simp [scanSeq]

public theorem scanSeq_nonneg (c : Hand n) (k : ℕ) : 0 ≤ scanSeq c k := by
  unfold scanSeq
  omega

public theorem scanSeq_lt_three (c : Hand n) (k : ℕ) : scanSeq c k < 3 := by
  unfold scanSeq
  omega

/-- The triplet-greedy sequence coefficients satisfy the scan recurrence. -/
public theorem scanSeq_recurrence (c : Hand n) {k : ℕ} (hk : 0 < k) :
    scanSeq c k = (c.atRank k - scanSeq c (k - 1) - scanSeq c (k - 2)) % 3 := by
  have h := sequenceCoeff_recurrence c hk
  unfold scanSeq
  omega

/-- The greedy sequence coefficient is a weighted prefix sum reduced modulo three. -/
public theorem scanSeq_closed_form (c : Hand n) (j : ℕ) :
    scanSeq c j = (∑ k ∈ Finset.range (j + 1), ((j - k + 1 : ℕ) : ℤ) * c.atRank k) % 3 := by
  unfold scanSeq sequenceCoeff prefixClass
  rw [← Finset.sum_sub_distrib]
  apply sum_modEq
  intro k hk
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h : ((if k % 3 = j % 3 then (1 : ℤ) else 0) -
      (if k % 3 = (j + 2) % 3 then (1 : ℤ) else 0)) ≡
        ((j - k + 1 : ℕ) : ℤ) [ZMOD 3] := by
    unfold Int.ModEq
    rw [Int.natCast_add, Int.ofNat_sub hkj]
    split_ifs <;> omega
  simpa only [sub_mul, ite_mul, one_mul, zero_mul] using h.mul_right (c.atRank k)

/-- The number of triplets left over at a rank after accounting for sequences. -/
@[expose] public def scanTrip (c : Hand n) (i : Rank n) : ℤ :=
  (c i - scanSeq c (i.number - 1) - scanSeq c (i.number - 2)) / 3

/-- Including its terminal coefficients, the scan accounts for every tile. -/
public theorem scan_eq (c : Hand n) (i : Rank n) :
    c i = scanSeq c i.number + scanSeq c (i.number - 1) + scanSeq c (i.number - 2) +
      3 * scanTrip c i := by
  rw [scanTrip, scanSeq_recurrence c i.number_pos, Hand.atRank_number]
  omega

/-- The placement candidate yielded by the triplet-greedy scan. Its hand agrees with the input
when both terminal sequence coefficients vanish. -/
@[expose] public def scanPlacement (c : Hand n) : MeldPlacement n :=
  ⟨fun i => scanSeq c (i.val + 1), scanTrip c⟩

public theorem scanPlacement_canonical (c : Hand n) : (scanPlacement c).Canonical :=
  fun _ => ⟨scanSeq_nonneg _ _, scanSeq_lt_three _ _⟩

/-- Vanishing terminal coefficients make the candidate an actual virtual placement. -/
public theorem scanPlacement_hand (c : Hand n)
    (h : scanSeq c (3 * n - 1) = 0 ∧ scanSeq c (3 * n) = 0) :
    (scanPlacement c).hand = c := by
  funext i
  rw [MeldPlacement.hand_apply, scanPlacement,
    seqAt_restrict (scanSeq_zero c) h i.number_le,
    seqAt_restrict (scanSeq_zero c) h (by have := i.number_le; omega),
    seqAt_restrict (scanSeq_zero c) h (by have := i.number_le; omega),
    ← scan_eq]

private theorem scanSeq_eq_of_recurrence (c : Hand n) (s : ℕ → ℤ) {m : ℕ}
    (hzero : s 0 = 0)
    (hrec : ∀ k, 0 < k → k ≤ m → s k =
      (c.atRank k - s (k - 1) - s (k - 2)) % 3) :
    ∀ k ≤ m, s k = scanSeq c k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hz : k = 0
    · simp [hz, hzero]
    · have h₁ := ih (k - 1) (by omega) (by omega)
      have h₂ := ih (k - 2) (by omega) (by omega)
      rw [hrec k (by omega) hk, h₁, h₂, ← scanSeq_recurrence c (by omega)]

/-- The scan recovers each sequence coefficient of a canonical placement. -/
public theorem MeldPlacement.Canonical.seqAt_eq_scanSeq {p : MeldPlacement n}
    (hp : p.Canonical) {k : ℕ} (hk : k ≤ 3 * n) :
    seqAt p.seq k = scanSeq p.hand k := by
  refine scanSeq_eq_of_recurrence p.hand (seqAt p.seq) (seqAt_zero _) ?_ k hk
  intro j hj hjn
  let i : Rank n := ⟨j - 1, by omega⟩
  have hi : i.number = j := by
    simp only [Rank.number, i]
    omega
  rw [← hi, Hand.atRank_number, MeldPlacement.hand_apply]
  have h := hp.seqAt_bounds i.number
  omega

/-- A canonical placement is precisely the candidate obtained by scanning its hand. -/
public theorem MeldPlacement.Canonical.eq_scanPlacement {p : MeldPlacement n}
    (hp : p.Canonical) : p = scanPlacement p.hand := by
  ext i
  · rw [← seqAt_start p.seq i, hp.seqAt_eq_scanSeq (by omega)]
    rfl
  · have h₁ := hp.seqAt_eq_scanSeq (k := i.number) i.number_le
    have h₂ := hp.seqAt_eq_scanSeq (k := i.number - 1) (by have := i.number_le; omega)
    have h₃ := hp.seqAt_eq_scanSeq (k := i.number - 2) (by have := i.number_le; omega)
    have he := p.hand_apply i
    have hs := scan_eq p.hand i
    change p.trip i = scanTrip p.hand i
    omega

/-- A virtual meld placement exists exactly when both terminal scan coefficients vanish. -/
public theorem virtuallyMeldable_iff_scan (c : Hand n) :
    VirtuallyMeldable c ↔ scanSeq c (3 * n - 1) = 0 ∧ scanSeq c (3 * n) = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    by_cases hn : 0 < n
    · rw [← p.hand_normalize]
      refine ⟨?_, ?_⟩
      · rw [← p.normalize_canonical.seqAt_eq_scanSeq (by omega), seqAt_eq_zero_of_lt _ (by omega)]
      · rw [← p.normalize_canonical.seqAt_eq_scanSeq le_rfl, seqAt_eq_zero_of_lt _ (by omega)]
    · obtain rfl : n = 0 := by omega
      exact ⟨scanSeq_zero _, scanSeq_zero _⟩
  · intro h
    exact ⟨scanPlacement c, scanPlacement_hand c h⟩

/-- When a virtual meld placement exists, it has exactly one canonical form. -/
public theorem VirtuallyMeldable.existsUnique_canonical {c : Hand n} (hc : VirtuallyMeldable c) :
    ∃! p : MeldPlacement n, p.Canonical ∧ p.hand = c := by
  refine ⟨scanPlacement c, ⟨scanPlacement_canonical c,
    scanPlacement_hand c ((virtuallyMeldable_iff_scan c).mp hc)⟩, ?_⟩
  intro p hp
  rw [hp.1.eq_scanPlacement, hp.2]

public theorem Meldable.virtuallyMeldable {c : Hand n} (hc : Meldable c) :
    VirtuallyMeldable c := by
  obtain ⟨p, _, h⟩ := hc
  exact ⟨p, h⟩

/-- Meldability requires vanishing terminal sequence coefficients and nonnegative triplet
coefficients. -/
public theorem meldable_iff_scan (c : Hand n) :
    Meldable c ↔ (scanSeq c (3 * n - 1) = 0 ∧ scanSeq c (3 * n) = 0) ∧
      ∀ i, 0 ≤ scanTrip c i := by
  constructor
  · intro hc
    refine ⟨(virtuallyMeldable_iff_scan c).mp hc.virtuallyMeldable, ?_⟩
    obtain ⟨p, hp, rfl⟩ := hc
    have h := p.normalize_nonneg hp
    rw [p.normalize_canonical.eq_scanPlacement, p.hand_normalize] at h
    exact h.2
  · rintro ⟨hb, ht⟩
    exact ⟨scanPlacement c, ⟨fun i => scanSeq_nonneg c (i.val + 1), ht⟩,
      scanPlacement_hand c hb⟩

/-- For a canonical placement, nonnegative triplet coefficients suffice for meldability. -/
public theorem MeldPlacement.Canonical.meldable_iff {p : MeldPlacement n} (hp : p.Canonical) :
    Meldable p.hand ↔ 0 ≤ p.trip := by
  constructor
  · intro h
    have ht := ((meldable_iff_scan _).mp h).2
    rw [hp.eq_scanPlacement]
    exact ht
  · exact fun ht => ⟨p, ⟨fun i => (hp i).1, ht⟩, rfl⟩

/-- The greedy placement of a meldable hand is a nonnegative witness. -/
public theorem Meldable.scanPlacement_spec {c : Hand n} (h : Meldable c) :
    (scanPlacement c).Nonneg ∧ (scanPlacement c).hand = c := by
  have hc := (meldable_iff_scan c).mp h
  exact ⟨⟨fun i => (scanPlacement_canonical c i).1, hc.2⟩, scanPlacement_hand c hc.1⟩

/-- A triplet can be removed from a meldable hand exactly when it occurs in the greedy
placement. -/
public theorem Meldable.sub_triplet_iff {c : Hand n} (h : Meldable c) (i : Rank n) :
    Meldable (c - Hand.triplet i) ↔ 1 ≤ scanTrip c i := by
  let p := scanPlacement c
  obtain ⟨hp, he⟩ := h.scanPlacement_spec
  have hc : (p.subTriplet i).Canonical := scanPlacement_canonical c
  have he' : c - Hand.triplet i = (p.subTriplet i).hand := by
    rw [MeldPlacement.hand_subTriplet, he]
  rw [he', hc.meldable_iff]
  constructor
  · intro ht
    have hi := ht i
    simp only [MeldPlacement.subTriplet, Pi.sub_apply, Hand.tile_apply, ite_true,
      Pi.zero_apply] at hi
    exact le_of_sub_nonneg hi
  · intro hi k
    have ht : 0 ≤ p.trip k := hp.2 k
    simp only [MeldPlacement.subTriplet, Pi.zero_apply, Pi.sub_apply, Hand.tile_apply]
    split
    · rename_i hk
      subst k
      exact sub_nonneg.mpr hi
    · omega

/-- Every meldable hand has a unique nonnegative canonical placement. -/
public theorem Meldable.existsUnique_canonical {c : Hand n} (hc : Meldable c) :
    ∃! p : MeldPlacement n, p.Nonneg ∧ p.Canonical ∧ p.hand = c := by
  obtain ⟨hb, ht⟩ := (meldable_iff_scan c).mp hc
  refine ⟨scanPlacement c, ⟨⟨fun i => scanSeq_nonneg _ _, ht⟩, scanPlacement_canonical c,
    scanPlacement_hand c hb⟩, ?_⟩
  intro p hp
  rw [hp.2.1.eq_scanPlacement, hp.2.2]

/-- The penultimate scan coefficient compares classes 2 and 1 modulo three. -/
public theorem scanSeq_penultimate (c : Hand n) :
    scanSeq c (3 * n - 1) = (c.classSize 2 - c.classSize 1) % 3 := by
  rw [scanSeq, sequenceCoeff_penultimate]

/-- The final scan coefficient compares classes 0 and 2 modulo three. -/
public theorem scanSeq_last (c : Hand n) :
    scanSeq c (3 * n) = (c.classSize 0 - c.classSize 2) % 3 := by
  rw [scanSeq, sequenceCoeff_last]

/-- Matching class sizes modulo three characterize virtual meldability. -/
public theorem virtuallyMeldable_iff_classSize (c : Hand n) :
    VirtuallyMeldable c ↔
      (c.classSize 0 ≡ c.classSize 1 [ZMOD 3]) ∧
      (c.classSize 1 ≡ c.classSize 2 [ZMOD 3]) := by
  rw [virtuallyMeldable_iff_scan, scanSeq_penultimate, scanSeq_last]
  unfold Int.ModEq
  omega

/-- Size and rank sum characterize virtual meldability modulo three. -/
public theorem virtuallyMeldable_iff_size_rankSum (c : Hand n) :
    VirtuallyMeldable c ↔ c.size % 3 = 0 ∧ c.rankSum % 3 = 0 :=
  (virtuallyMeldable_iff_classSize c).trans c.classSize_modEq_iff

public theorem Meldable.size_mod {c : Hand n} (hc : Meldable c) : c.size % 3 = 0 :=
  ((virtuallyMeldable_iff_size_rankSum c).mp hc.virtuallyMeldable).1

public theorem Meldable.rankSum_mod {c : Hand n} (hc : Meldable c) : c.rankSum % 3 = 0 :=
  ((virtuallyMeldable_iff_size_rankSum c).mp hc.virtuallyMeldable).2

/-- Two hands have the same greedy sequence coefficients through a prefix exactly when their
multiplicities agree modulo three through that prefix. -/
public theorem scanSeq_congr_iff (c d : Hand n) (k : ℕ) :
    (∀ i ≤ k, c.atRank i ≡ d.atRank i [ZMOD 3]) ↔
      ∀ i ≤ k, scanSeq c i = scanSeq d i := by
  constructor
  · intro h
    apply scanSeq_eq_of_recurrence d (scanSeq c) (scanSeq_zero c)
    intro i hi hik
    rw [scanSeq_recurrence c hi]
    specialize h i hik
    unfold Int.ModEq at h
    omega
  · intro h i hik
    by_cases hi : i = 0
    · simp [hi]
    · have h₀ := h i hik
      have h₁ := h (i - 1) (by omega)
      have h₂ := h (i - 2) (by omega)
      have hc := scanSeq_recurrence c (k := i) (by omega)
      have hd := scanSeq_recurrence d (k := i) (by omega)
      unfold Int.ModEq
      omega

end Ninegates
