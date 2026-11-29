module

public import HomBin.Defs

@[expose] public section

open Finset MvPolynomial

namespace HomBin

def andInd (k : ℕ) (x : Fin k → ZMod 2) : ZMod 2 := ∏ i, x i

variable {R : Type*} [CommRing R]

def mixedDiff {k : ℕ} (a b : R) (F : (Fin k → R) → R) : R :=
  ∑ t ∈ (univ : Finset (Fin k)).powerset,
    (-1) ^ (univ \ t).card * F (fun l => if l ∈ t then b else a)

lemma mixedDiff_monomial {k : ℕ} (a b : R) (m : Fin k → ℕ) :
    mixedDiff a b (fun u => ∏ l, u l ^ m l) = ∏ l, (b ^ m l - a ^ m l) := by
  simp only [mixedDiff, sub_eq_add_neg, Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [ite_pow]
  rw [Finset.prod_ite, Finset.prod_neg]
  have h1 : (univ : Finset (Fin k)).filter (· ∈ t) = t := by ext; simp
  have h2 : (univ : Finset (Fin k)).filter (· ∉ t) = univ \ t := by ext; simp
  rw [h1, h2]
  ring

lemma mixedDiff_eval {k : ℕ} (a b : R) (q : MvPolynomial (Fin k) R) :
    mixedDiff a b (fun u => eval u q) =
      ∑ m ∈ q.support, q.coeff m * ∏ l, (b ^ m l - a ^ m l) := by
  simp only [← mixedDiff_monomial]
  simp only [mixedDiff, MvPolynomial.eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => ?_
  ring

lemma mixedDiff_low {k : ℕ} (a b : R) (q : MvPolynomial (Fin k) R) (hq : q.totalDegree < k) :
    mixedDiff a b (fun u => eval u q) = 0 := by
  rw [mixedDiff_eval]
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨i, hi⟩ : ∃ i, m i = 0 := by
    by_contra h
    push Not at h
    have h1 := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    have h2 : ∑ _i : Fin k, 1 ≤ ∑ i, m i :=
      Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.mpr (h i)
    simp at h2
    omega
  rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]

theorem andInd_not_lowDegree (k : ℕ) (j : ZMod 2 → R) (q : MvPolynomial (Fin k) R)
    (hq : q.totalDegree < k) : ¬ IsEmbedding (andInd k) j q := by
  rintro ⟨hj, h⟩
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hq
  have hval : ∀ t : Finset (Fin k), eval (fun l => if l ∈ t then j 1 else j 0) q =
      j 0 + (j 1 - j 0) * ∏ l, (if l ∈ t then (1 : R) else 0) := by
    intro t
    have hpt : (fun l => if l ∈ t then j 1 else j 0) =
        j ∘ (fun l => if l ∈ t then (1 : ZMod 2) else 0) := by
      funext l; simp only [Function.comp_apply]; split_ifs <;> rfl
    rw [hpt, ← h]
    by_cases ht : ∀ l, l ∈ t
    · have hA : andInd k (fun l => if l ∈ t then (1 : ZMod 2) else 0) = 1 := by
        simp [andInd, ht]
      rw [hA]
      simp [ht]
    · push Not at ht
      obtain ⟨i, hi⟩ := ht
      have hA : andInd k (fun l => if l ∈ t then (1 : ZMod 2) else 0) = 0 :=
        Finset.prod_eq_zero (mem_univ i) (by simp [hi])
      rw [hA, Finset.prod_eq_zero (mem_univ i) (by simp [hi])]
      ring
  have key : mixedDiff (j 0) (j 1) (fun u => eval u q) =
      j 0 * mixedDiff (0 : R) 1 (fun u => ∏ l, u l ^ (fun _ => 0 : Fin k → ℕ) l) +
        (j 1 - j 0) * mixedDiff (0 : R) 1 (fun u => ∏ l, u l ^ (fun _ => 1 : Fin k → ℕ) l) := by
    simp only [mixedDiff, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hval t]
    simp only [pow_zero, Finset.prod_const_one, pow_one]
    ring
  rw [mixedDiff_low _ _ q hq, mixedDiff_monomial, mixedDiff_monomial] at key
  simp only [pow_zero, sub_self, pow_one, sub_zero] at key
  rw [Finset.prod_eq_zero (mem_univ ⟨0, hk⟩) rfl, Finset.prod_const_one] at key
  have h10 : j 1 = j 0 := by linear_combination -key
  exact absurd (hj h10) (by decide)

lemma val_prod_zmod2 {k : ℕ} (x : Fin k → ZMod 2) :
    (((∏ i, x i : ZMod 2).val : ℕ) : ℤ) = ∏ i, (((x i).val : ℕ) : ℤ) := by
  induction k with
  | zero => rw [Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_empty]; rfl
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← ih (fun i => x i.succ)]
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h01 (x 0) with h | h <;> rw [h]
    · simp only [zero_mul, ZMod.val_zero, Nat.cast_zero]
    · simp only [one_mul, ZMod.val_one, Nat.cast_one]

theorem andInd_represented (k : ℕ) :
    (∏ i : Fin k, MvPolynomial.X i : MvPolynomial (Fin k) ℤ).IsHomogeneous k ∧
      IsEmbedding (andInd k) (fun x : ZMod 2 => ((x.val : ℕ) : ℤ)) (∏ i, MvPolynomial.X i) := by
  refine ⟨?_, fun a b hab => ?_, fun x => ?_⟩
  · simpa using MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin k))
      (fun i => (MvPolynomial.X i : MvPolynomial (Fin k) ℤ)) (fun _ => 1)
      (fun i _ => MvPolynomial.isHomogeneous_X ℤ i)
  · exact ZMod.val_injective 2 (Nat.cast_injective hab)
  · simp only [andInd, map_prod, MvPolynomial.eval_X, Function.comp_apply]
    exact val_prod_zmod2 x

end HomBin
