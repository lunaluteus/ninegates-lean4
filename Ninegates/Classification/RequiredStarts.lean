/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
module

public import Ninegates.TileMove
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Card

/-!
# Required sequence starts

A tile that can move anywhere within its class requires one sequence per gap
between consecutive ranks of that class. This is the counting argument in the
proof of the main theorem of *Beyond Nine Gates* (arXiv:2611.06944).
-/

namespace Ninegates

variable {n a b u : ℕ}

/-- The starts required for moving a tile from the rank numbered `a + 3 * u` anywhere in
its class. Here `a` is the first rank in that class. -/
@[expose] public def requiredStart (n a u : ℕ) (ha : 1 ≤ a) (hb : a ≤ 3)
    (k : Fin (n - 1)) : SeqStart n :=
  ⟨a - 1 + 3 * k.val + (if k.val < u then 1 else 0), by
    have hk := k.isLt
    split <;> omega⟩

public theorem requiredStart_number (ha : 1 ≤ a) (hb : a ≤ 3) (k : Fin (n - 1)) :
    (requiredStart n a u ha hb k).val + 1 = a + 3 * k.val + (if k.val < u then 1 else 0) := by
  simp only [requiredStart]
  omega

private theorem requiredStart_injective (ha : 1 ≤ a) (hb : a ≤ 3) :
    Function.Injective (requiredStart n a u ha hb) := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [requiredStart] at he
  apply Fin.ext
  by_cases hi : i.val < u <;> by_cases hj : j.val < u <;> simp only [hi, hj, ite_true,
    ite_false] at he <;> omega

/-- The set of starts required for moves within a residue class. -/
@[expose] public def requiredStarts (n a u : ℕ) (ha : 1 ≤ a) (hb : a ≤ 3) :
    Finset (SeqStart n) :=
  Finset.univ.image (requiredStart n a u ha hb)

public theorem requiredStart_mem (ha : 1 ≤ a) (hb : a ≤ 3) (k : Fin (n - 1)) :
    requiredStart n a u ha hb k ∈ requiredStarts n a u ha hb :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

@[simp] public theorem card_requiredStarts (ha : 1 ≤ a) (hb : a ≤ 3) :
    (requiredStarts n a u ha hb).card = n - 1 := by
  rw [requiredStarts, Finset.card_image_of_injective _ (requiredStart_injective ha hb)]
  simp

public theorem mem_requiredStarts_iff (ha : 1 ≤ a) (hb : a ≤ 3) {s : SeqStart n} :
    s ∈ requiredStarts n a u ha hb ↔
      ∃ k : Fin (n - 1), s.val + 1 = a + 3 * k.val + (if k.val < u then 1 else 0) := by
  simp only [requiredStarts, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, requiredStart_number ha hb k⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, Fin.ext ?_⟩
    have h := requiredStart_number (u := u) ha hb k
    omega

/-- If moving a tile to any congruent rank preserves sequential meldability, every
required start has positive coefficient in the original placement. -/
public theorem one_le_of_mem_requiredStarts {σ : SeqStart n → ℤ} (hσ : 0 ≤ σ)
    {p : Rank n} (ha : 1 ≤ a) (hb : a ≤ 3) (hp : p.number = a + 3 * u)
    (hmoves : ∀ i : Rank n, i.residue = p.residue →
      SequentiallyMeldable (move (sequenceHand σ) p i))
    {s : SeqStart n} (hs : s ∈ requiredStarts n a u ha hb) : 1 ≤ σ s := by
  obtain ⟨k, hk⟩ := (mem_requiredStarts_iff ha hb).mp hs
  have hkl := k.isLt
  have hpn := p.number_le
  have hpos := p.number_pos
  by_cases hku : k.val < u
  · let i : Rank n := ⟨a - 1, by omega⟩
    have hin : i.number = a := by simp only [i, Rank.number]; omega
    have hm : i.residue = p.residue := by
      apply Fin.ext
      simp only [Rank.residue, hin, hp]
      omega
    have hle : i ≤ p := by
      apply Fin.le_iff_val_le_val.mpr
      simp only [Rank.number] at hin hp
      omega
    apply ((sequentiallyMeldable_move_left_iff hσ hle).mp (hmoves i hm)).2
    simp only [shiftedStart, hin, hp, hku, ite_true] at hk ⊢
    omega
  · let i : Rank n := ⟨a - 1 + 3 * (n - 1), by omega⟩
    have hin : i.number = a + 3 * (n - 1) := by simp only [i, Rank.number]; omega
    have hm : i.residue = p.residue := by
      apply Fin.ext
      simp only [Rank.residue, hin, hp]
      omega
    have hle : p ≤ i := by
      apply Fin.le_iff_val_le_val.mpr
      simp only [Rank.number] at hin hp
      omega
    apply ((sequentiallyMeldable_move_right_iff hσ hle).mp (hmoves i hm)).2
    simp only [shiftedStart, hin, hp, hku, ite_false] at hk ⊢
    omega

/-- At least one sequence per required start contributes at least the cardinality
of that set to the total count. -/
public theorem required_card_le_sum {σ : SeqStart n → ℤ} (hσ : 0 ≤ σ)
    {S : Finset (SeqStart n)} (hS : ∀ k ∈ S, 1 ≤ σ k) :
    (S.card : ℤ) ≤ ∑ k, σ k := by
  have hle : (∑ _k ∈ S, (1 : ℤ)) ≤ ∑ k ∈ S, σ k :=
    Finset.sum_le_sum hS
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
  exact hle.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _ => hσ i))

/-- If there are as many sequences as required starts, the required set determines
the whole placement. -/
public theorem coeff_eq_indicator_of_required_card {σ : SeqStart n → ℤ} (hσ : 0 ≤ σ)
    {S : Finset (SeqStart n)} (hS : ∀ k ∈ S, 1 ≤ σ k) (hc : ∑ k, σ k = S.card) :
    σ = fun k => if k ∈ S then 1 else 0 := by
  classical
  let δ : SeqStart n → ℤ := fun k => if k ∈ S then 1 else 0
  have hle : δ ≤ σ := fun k => by
    by_cases hk : k ∈ S
    · simpa only [δ, hk, ite_true] using hS k hk
    · simpa only [δ, hk, ite_false, Pi.zero_apply] using hσ k
  have hδ : ∑ k, δ k = (S.card : ℤ) := by
    simp [δ]
  funext k
  have hkle := hle k
  by_contra hne
  have hlt : δ k < σ k := lt_of_le_of_ne hkle (Ne.symm hne)
  have hsum := Finset.sum_lt_sum (fun j _ => hle j) ⟨k, Finset.mem_univ k, hlt⟩
  rw [hδ, hc] at hsum
  exact (lt_irrefl _ hsum)

public theorem rank_number_as_class_index {r : Rank n} {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 3)
    (hr : r.number % 3 = a % 3) : ∃ k < n, r.number = a + 3 * k := by
  have hp := r.number_pos
  have hl := r.number_le
  exact ⟨(r.number - 1) / 3, by omega, by omega⟩

public theorem coeffs_eq_of_required {σ τ : SeqStart n → ℤ} (hs : 0 ≤ σ) (ht : 0 ≤ τ)
    {S : Finset (SeqStart n)} (hsS : ∀ k ∈ S, 1 ≤ σ k) (htS : ∀ k ∈ S, 1 ≤ τ k)
    (hcard : S.card = n) (hsn : ∑ k, σ k = n) (htn : ∑ k, τ k = n) : σ = τ := by
  rw [coeff_eq_indicator_of_required_card hs hsS (by rw [hsn, hcard]),
    coeff_eq_indicator_of_required_card ht htS (by rw [htn, hcard])]

public theorem atMostOne_outside {σ : SeqStart n → ℤ} (hσ : 0 ≤ σ)
    (hcount : ∑ k, σ k = n) {S : Finset (SeqStart n)} (hc : S.card = n - 1)
    (hS : ∀ k ∈ S, 1 ≤ σ k) (hn : 1 ≤ n)
    {s t : SeqStart n} (hs : s ∉ S) (ht : t ∉ S)
    (hss : 1 ≤ σ s) (htt : 1 ≤ σ t) : s = t := by
  by_contra hst
  have hh : s ∉ insert t S := by simp [hst, hs]
  have hf : ∀ k ∈ insert s (insert t S), 1 ≤ σ k := by
    simp only [Finset.mem_insert]
    rintro k (rfl | rfl | hk)
    · exact hss
    · exact htt
    · exact hS k hk
  have hc' := required_card_le_sum hσ hf
  rw [Finset.card_insert_of_notMem hh, Finset.card_insert_of_notMem ht, hc, hcount] at hc'
  omega

end Ninegates
