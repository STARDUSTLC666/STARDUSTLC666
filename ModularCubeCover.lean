/-
Copyright (c) 2026 STARDUST. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Developed for STARDUST with AI assistance.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Modular covers of the Boolean cube

A prime p forbids a subset S if p divides one plus its weight sum.
The library bounds the number of rational affine hyperplanes needed to
cover those vertices while avoiding the empty set. When the total cost
is smaller than the dimension, a nonempty admissible subset exists.

The main entry points are `exists_avoiding_subset`, `exists_coprime_subset`
and `three_layers`. The argument is independent of any specific sequence
of weights. The index d in `cost d p` denotes dimension minus one.
-/

@[expose] public section

open Finset
namespace ModularCubeCover

private lemma altMask {d : ℕ} (A : Finset (Fin d)) (ha : A.card < d) :
    (∑ S ∈ (univ : Finset (Fin d)).powerset, if A ⊆ S then (-1 : ℚ)^S.card else 0) = 0 := by
  obtain ⟨j,hj,hja⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (univ : Finset (Fin d)).card by simpa using ha)
  let U := (univ : Finset (Fin d)).erase j
  have hu : j ∉ U := notMem_erase _ _
  have hd : Disjoint U.powerset (U.powerset.image (insert j)) := by
    refine disjoint_left.mpr ?_
    intro S hS hSi
    obtain ⟨T,_,rfl⟩ := mem_image.mp hSi
    exact hu ((mem_powerset.mp hS) (mem_insert_self _ _))
  have hi : Set.InjOn (insert j) (U.powerset : Set (Finset (Fin d))) :=
    insert_erase_invOn.2.injOn.mono fun S hS => notMem_mono (mem_powerset.mp hS) hu
  rw [show (univ : Finset (Fin d)) = insert j U from (insert_erase hj).symm,
    powerset_insert, sum_union hd, sum_image hi, ← sum_add_distrib]
  refine sum_eq_zero (fun S hS => ?_)
  have hjS : j ∉ S := notMem_mono (mem_powerset.mp hS) hu
  simp only [subset_insert_iff_of_notMem hja,card_insert_of_notMem hjS,pow_succ]
  split <;> simp

private def altProd {d : ℕ} (v : ℕ → Fin d → ℚ)
    (P : Finset ℕ) (A S : Finset (Fin d)) : ℚ :=
  (if A ⊆ S then (-1 : ℚ)^S.card else 0) * ∏ p ∈ P, (1 + ∑ i ∈ S, v p i)

private lemma altStep {d : ℕ} (v : ℕ → Fin d → ℚ)
    (P : Finset ℕ) (A S : Finset (Fin d)) (q : ℕ) (hq : q ∉ P) :
    altProd v (insert q P) A S = altProd v P A S +
      ∑ i, v q i * altProd v P (insert i A) S := by
  have e : (∑ i, v q i * altProd v P (insert i A) S) =
      (∑ i ∈ S, v q i) * altProd v P A S := by
    rw [sum_mul, ← Fintype.sum_ite_mem S (fun i => v q i * altProd v P A S)]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ S <;> simp [altProd, insert_subset_iff, hi]
  rw [e]
  unfold altProd
  rw [prod_insert hq]
  ring

/-- The full alternating difference kills any product of fewer than d affine
    forms, even after multiplying by a monomial of suitably small degree. -/
private lemma altVanish {d : ℕ} (v : ℕ → Fin d → ℚ)
    (P : Finset ℕ) (A : Finset (Fin d)) (h : A.card + P.card < d) :
    ∑ S ∈ (univ : Finset (Fin d)).powerset, altProd v P A S = 0 := by
  induction P using Finset.induction_on generalizing A with
  | empty =>
    simp only [altProd, prod_empty, mul_one]
    exact altMask A (by simpa using h)
  | @insert q P hq ih =>
    rw [card_insert_of_notMem hq] at h
    simp_rw [altStep v P A _ q hq]
    rw [sum_add_distrib, ih A (by omega), zero_add, sum_comm]
    refine sum_eq_zero (fun i _ => ?_)
    rw [← mul_sum, ih (insert i A) (by have := card_insert_le i A; omega), mul_zero]

/-- Affine hyperplanes avoiding the origin must number at least d to
    cover every other vertex of the Boolean cube in dimension d. -/
theorem affine_cover {d : ℕ} (P : Finset ℕ) (v : ℕ → Fin d → ℚ)
    (hc : ∀ S : Finset (Fin d), S.Nonempty → ∃ p ∈ P, (1:ℚ) + ∑ i ∈ S, v p i = 0) :
    d ≤ P.card := by
  by_contra! h
  have hz := altVanish v P ∅ (by simpa using h)
  rw [sum_eq_single_of_mem ∅ (empty_mem_powerset _) (fun S _ hn => ?_)] at hz
  · simp [altProd] at hz
  · obtain ⟨p,hp,he⟩ := hc S (nonempty_iff_ne_empty.mpr hn)
    unfold altProd
    rw [prod_eq_zero hp he, mul_zero]

end ModularCubeCover

open Matrix
namespace ModularCubeCover
set_option maxHeartbeats 800000
/-- The principal minor inequality via Cauchy–Schwarz on a column of the adjugate. -/
private lemma hadamardStep {k : ℕ} (N : Matrix (Fin (k+1)) (Fin (k+1)) ℤ)
    (hN : N.PosDef) :
    N.det ≤ N 0 0 * (N.submatrix Fin.succ Fin.succ).det := by
  let M := N.submatrix Fin.succ Fin.succ
  let v : Fin (k+1) → ℤ := N.adjugate.col 0
  have hv : v 0 = M.det := by simp [M, v, adjugate_fin_succ_eq_det_submatrix]
  have he : N *ᵥ v = Pi.single 0 N.det := by
    ext i
    simp [v, ← col_mul_eq_mulVec_col, mul_adjugate, Matrix.intCast_apply, Pi.single_apply]
  have h := hN.star_dotProduct_mulVec_mul_le (Pi.single 0 1) v
  have hs : N.det * N.det ≤ N 0 0 * (M.det * N.det) := by
    simpa [he, hv] using h
  exact le_of_mul_le_mul_right (by rwa [mul_assoc]) hN.det_pos

private lemma hadamardGram {k : ℕ} (N : Matrix (Fin k) (Fin k) ℤ) (hN : N.PosDef)
    (b : ℤ) (h : ∀ i, N i i = b) : N.det ≤ b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hM := hN.submatrix (Fin.succ_injective k)
    have hh := ih _ hM (fun i => h i.succ)
    refine (hadamardStep N hN).trans ?_
    rw [pow_succ', h 0]
    exact mul_le_mul_of_nonneg_left hh (by rw [← h 0];exact hN.diag_pos.le)
private lemma hadamardSquare {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hA : ∀ i j, A i j = 1 ∨ A i j = -1) :
    A.det ^ 2 ≤ (Fintype.card ι : ℤ) ^ Fintype.card ι := by
  by_cases hz : A.det = 0
  · rw [hz,zero_pow (by decide : 2 ≠ 0)]
    exact pow_nonneg (by simp) _
  let e := (Fintype.equivFin ι).symm
  have hg := PosDef.conjTranspose_mul_self A (mulVec_injective_of_det_ne_zero hz)
  have hd : ∀ i, (Aᴴ * A) i i = (Fintype.card ι : ℤ) := by
    intro i
    rw [Matrix.mul_apply]
    have eq (j : ι) : Aᴴ i j * A j i = 1 := by
      rcases hA j i with h|h <;> simp [h]
    simp only [eq]
    simp
  have h := hadamardGram _ (hg.submatrix e.injective) (Fintype.card ι) (fun i => hd (e i))
  rw [det_submatrix_equiv_self, det_mul, det_conjTranspose,star_trivial,←pow_two] at h
  exact h

/-- Adjoin a column and row of ones to a 0-1 matrix after replacing x by 1 − 2x.
    Its Gram determinant bounds the square of the original determinant. -/
theorem binary_det_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (2^d * M.det.natAbs)^2 ≤ (d+1)^(d+1) := by
  let B : Matrix Unit (Fin d) ℤ := Matrix.of (fun _ _ => 1)
  let C : Matrix (Fin d) Unit ℤ := Matrix.of (fun _ _ => 1)
  let D : Matrix (Fin d) (Fin d) ℤ := C * B + (-2 : ℤ) • M
  let N := fromBlocks (1 : Matrix Unit Unit ℤ) B C D
  have hn : ∀ i j, N i j = 1 ∨ N i j = -1 := by
    rintro (⟨⟩|i) (⟨⟩|j)
    · simp [N]
    · simp [N,B]
    · simp [N,C]
    change D i j = 1 ∨ D i j = -1
    simp only [D, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases hM i j with h|h <;> norm_num [B,C,Matrix.mul_apply,h]
  have hd : N.det = (-2 : ℤ)^d * M.det := by
    unfold N D
    rw [det_fromBlocks_one₁₁,add_sub_cancel_left,det_smul,Fintype.card_fin]
  have hs := hadamardSquare N hn
  rw [hd,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,add_comm 1 d] at hs
  rw [← Int.ofNat_le, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, mul_pow, Int.natAbs_sq]
  rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, neg_sq, ← pow_mul, mul_comm 2 d, pow_mul] at hs
  exact hs

end ModularCubeCover

namespace ModularCubeCover
open Matrix Finset
set_option maxHeartbeats 1000000

/-- An integral linear functional separating a given vector from all Boolean
    vectors killed modulo p.  Choose a Boolean basis with a maximal set of
    killed columns.  Any nonzero replacement determinant would enlarge that set. -/
private theorem lift_zero_separate {d p : ℕ} (hp : p.Prime) (u b : Fin d → ℤ)
    (hb : ¬ (p:ℤ) ∣ u ⬝ᵥ b)
    (detBound : ∀ M : Matrix (Fin d) (Fin d) ℤ, (∀ i j, M i j = 0 ∨ M i j = 1) →
      M.det.natAbs < p) :
    ∃ a : Fin d → ℤ, a ⬝ᵥ b ≠ 0 ∧
      ∀ z : Fin d → ℤ, (∀ j, z j = 0 ∨ z j = 1) → (p:ℤ) ∣ u ⬝ᵥ z → a ⬝ᵥ z = 0 := by
  classical
  let T : Set (Matrix (Fin d) (Fin d) ℤ) :=
    {M | (∀ i j, M i j = 0 ∨ M i j = 1) ∧ M.det ≠ 0}
  let F : Matrix (Fin d) (Fin d) ℤ → Set (Fin d) :=
    fun M => {j | (p:ℤ) ∣ u ⬝ᵥ (fun i => M i j)}
  have hT : T.Nonempty := by
    refine ⟨1, ?_, by simp⟩
    intro i j
    simp only [Matrix.one_apply]
    split <;> simp
  obtain ⟨M, ⟨h01, hn⟩, hmax⟩ := Set.Finite.exists_maximalFor' F T (Set.toFinite _) hT
  have hd : ¬(p:ℤ) ∣ M.det := by
    intro h
    have hh := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_natCast] at hh
    exact (detBound M h01).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hh)
  have hi : ∃ i, i ∉ F M ∧ M.cramer b i ≠ 0 := by
    by_contra! h
    have ht : (p:ℤ) ∣ u ⬝ᵥ (M *ᵥ M.cramer b) := by
      rw [dotProduct_mulVec]
      apply dvd_sum
      intro j _
      by_cases hj : j ∈ F M
      · exact dvd_mul_of_dvd_left hj _
      · rw [h j hj, mul_zero]
        exact dvd_zero _
    rw [mulVec_cramer,dotProduct_smul,smul_eq_mul] at ht
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ht).elim hd hb
  obtain ⟨i,hi,hc⟩ := hi
  refine ⟨M.adjugate i, ?_, ?_⟩
  · rw [cramer_eq_adjugate_mulVec] at hc
    exact hc
  intro z hz hdiv
  change (M.adjugate *ᵥ z) i = 0
  rw [← cramer_eq_adjugate_mulVec,cramer_apply]
  by_contra hnon
  have hT' : M.updateCol i z ∈ T := by
    refine ⟨?_,hnon⟩
    intro j k
    by_cases hk : k = i
    · subst k
      simpa only [updateCol_self] using hz j
    · simpa only [updateCol_ne hk] using h01 j k
  have hle : F M ≤ F (M.updateCol i z) := by
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    change (p:ℤ) ∣ u ⬝ᵥ (fun k => M.updateCol i z k j)
    simp only [updateCol_ne hji]
    exact hj
  apply hi
  apply hmax hT' hle
  change (p:ℤ) ∣ u ⬝ᵥ (fun k => M.updateCol i z k i)
  simpa only [updateCol_self] using hdiv

private def separatingFlip {d : ℕ} (B : Finset (Fin d)) (a : Fin d → ℤ) (i : Fin d) :=
  if i ∈ B then -a i else a i

private def separatingDiff {d : ℕ} (B S : Finset (Fin d)) (i : Fin d) : ℤ :=
  if i ∈ S then (if i ∈ B then 0 else 1) else (if i ∈ B then 1 else 0)

private theorem separatingIdentity {d : ℕ} (B S : Finset (Fin d)) (a : Fin d → ℤ) :
    a ⬝ᵥ separatingDiff B S = a ⬝ᵥ (fun i => if i ∈ B then 1 else 0) +
      ∑ i ∈ S, separatingFlip B a i := by
  have hsum : (∑ i ∈ S, separatingFlip B a i) =
      ∑ i, if i ∈ S then separatingFlip B a i else 0 := by
    rw [sum_ite_mem,univ_inter]
  rw [hsum,dotProduct,dotProduct,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ B <;> by_cases h' : i ∈ S <;>
    simp [separatingDiff,separatingFlip,h,h']

/-- If p exceeds the absolute determinant of each d-by-d Boolean matrix,
    the points of the cube for which p divides the shifted sum lie on
    a single rational affine hyperplane avoiding the origin. -/
theorem lift_obstruction {d p : ℕ} (hp : p.Prime) (w : Fin d → ℕ)
    (detBound : ∀ M : Matrix (Fin d) (Fin d) ℤ, (∀ i j, M i j = 0 ∨ M i j = 1) →
      M.det.natAbs < p) :
    ∃ v : Fin d → ℚ, ∀ S : Finset (Fin d),
      p ∣ (1 + ∑ i ∈ S, w i) → (1:ℚ) + ∑ i ∈ S, v i = 0 := by
  classical
  by_cases hex : ∃ B : Finset (Fin d), p ∣ (1 + ∑ i ∈ B, w i)
  swap
  · exact ⟨0,fun S h => False.elim (hex ⟨S,h⟩)⟩
  obtain ⟨B,hB⟩ := hex
  let u := separatingFlip B (fun i => (w i : ℤ))
  let b : Fin d → ℤ := fun i => if i ∈ B then 1 else 0
  have hcast (S : Finset (Fin d)) (hS : p ∣ (1 + ∑ i ∈ S, w i)) :
      (p:ℤ) ∣ 1 + ∑ i ∈ S, (w i : ℤ) := by
    simpa using (Int.natCast_dvd_natCast.mpr hS)
  have hu : u ⬝ᵥ b = -(∑ i ∈ B, (w i : ℤ)) := by
    rw [dotProduct,← sum_neg_distrib]
    have he (i : Fin d) : u i * b i = if i ∈ B then -(w i : ℤ) else 0 := by
      by_cases h : i ∈ B <;> simp [u,b,separatingFlip,h]
    simp only [he,sum_ite_mem,univ_inter]
  have hnb : ¬ (p:ℤ) ∣ u ⬝ᵥ b := by
    rw [hu]
    intro h
    have h1 : (p:ℤ) ∣ 1 := by simpa using dvd_add (hcast B hB) h
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one h1)
  obtain ⟨a,ha,hsep⟩ := lift_zero_separate hp u b hnb detBound
  have hac : (↑(a ⬝ᵥ b):ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  refine ⟨fun i => (separatingFlip B a i : ℚ) * (↑(a ⬝ᵥ b):ℚ)⁻¹, ?_⟩
  intro S hS
  have h01 (j : Fin d) : separatingDiff B S j = 0 ∨ separatingDiff B S j = 1 := by
    by_cases h : j ∈ B <;> by_cases h' : j ∈ S <;> simp [separatingDiff,h,h']
  have hdiv : (p:ℤ) ∣ u ⬝ᵥ separatingDiff B S := by
    rw [separatingIdentity]
    change (p:ℤ) ∣ u ⬝ᵥ b + ∑ i ∈ S, separatingFlip B u i
    have hf (i : Fin d) : separatingFlip B u i = (w i:ℤ) := by
      by_cases h : i ∈ B <;> simp [u,separatingFlip,h]
    simp only [hu,hf]
    rw [add_comm,← sub_eq_add_neg]
    simpa only [add_sub_add_left_eq_sub] using dvd_sub (hcast S hS) (hcast B hB)
  have he := hsep _ h01 hdiv
  rw [separatingIdentity] at he
  have hsum : (∑ i ∈ S, separatingFlip B a i) = -(a ⬝ᵥ b) := eq_neg_of_add_eq_zero_right he
  rw [← sum_mul,← Int.cast_sum,hsum,Int.cast_neg,neg_mul,mul_inv_cancel₀ hac,add_neg_cancel]

end ModularCubeCover

open Finset
namespace ModularCubeCover
set_option maxHeartbeats 1800000

/-- If except for one coordinate there is a scaling with total absolute
    weight less than Kp, the forbidden vertices lie on K parallel layers
    on each slice. The two lists of K layers can be translated to coincide. -/
theorem layers_of_scaled_weights {d p K : ℕ} (w : Fin (d+1) → ℕ) (hp : 0<p)
    (hscale : ∃ (a : ℤ) (u : Fin d → ℤ), ¬(p:ℤ) ∣ a ∧
      (∀ i, (p:ℤ) ∣ (u i - a * (w i.succ : ℤ))) ∧ (∑ i, |u i|) < (K:ℤ)*p) :
    ∃ v : Fin K → Fin (d+1) → ℚ, ∀ S : Finset (Fin (d+1)),
      p ∣ (1 + ∑ i ∈ S, w i) → ∃ j, (1:ℚ) + ∑ i ∈ S, v j i = 0 := by
  obtain ⟨a,u,na,du,hu⟩ := hscale
  have pos : 0 < (p:ℤ) := by omega
  let L := ∑ i, min (u i) 0
  let b := fun t : ℤ => (t + L - 1) % p + 1 - L
  have db (t : ℤ) : (p:ℤ) ∣ b t - t := by
    refine ⟨-((t+L-1)/p),?_⟩
    unfold b
    have := Int.emod_add_mul_ediv (t+L-1) p
    rw [mul_neg]
    omega
  let B := b (a*(1+w 0)) - b a
  let D (j : Fin K) := b a - (p:ℤ)*(j.val+1)
  have dn (j : Fin K) : D j ≠ 0 := by
    intro e
    have dv : (p:ℤ) ∣ b a := ⟨j.val+1, sub_eq_zero.mp e⟩
    exact na ((dvd_sub_right dv).mp (db a))
  let z : Fin (d+1) → ℤ := Fin.cons B u
  refine ⟨fun j i => (z i:ℚ) / (D j:ℚ),?_⟩
  intro S hS
  let T := univ.filter fun i : Fin d => i.succ ∈ S
  have split_sum {A : Type} [AddCommMonoid A] (f : Fin (d+1) → A) :
      (∑ i ∈ S, f i) = (if 0 ∈ S then f 0 else 0) + ∑ i ∈ T, f i.succ := by
    rw [← Fintype.sum_ite_mem S f,Fin.sum_univ_succ]
    simp only [T,sum_filter]
  have lo : L ≤ ∑ i ∈ T, u i := by
    rw [← Fintype.sum_ite_mem T u]
    apply sum_le_sum
    intro i _
    split <;> simp
  have hi : (∑ i ∈ T, u i) ≤ L + ∑ i, |u i| := by
    rw [← Fintype.sum_ite_mem T u]
    unfold L
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    split <;> simp only [abs_eq_max_neg] <;> omega
  let t := a * (1 + (if 0 ∈ S then (w 0:ℤ) else 0))
  have div : (p:ℤ) ∣ b t + ∑ i ∈ T, u i := by
    have hu' := dvd_sum (s:=T) (fun i _ => du i)
    rw [sum_sub_distrib,←mul_sum] at hu'
    rw [split_sum w] at hS
    have ht : (p:ℤ) ∣ t + a * ∑ i ∈ T, (w i.succ:ℤ) := by
      have hz := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hS) a
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ite,Nat.cast_zero,Nat.cast_sum] at hz
      unfold t
      rwa [← mul_add,add_assoc]
    convert dvd_add (dvd_add (db t) hu') ht using 1
    ring
  obtain ⟨l,hl⟩ := div
  have hpos : 0 < l := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos pos.le hh
    have := Int.emod_nonneg (t+L-1) pos.ne'
    unfold b at hl
    omega
  have hle : l ≤ K := by
    by_contra! hh
    have hy := mul_le_mul_of_nonneg_left (show (K:ℤ)+1 ≤ l by omega) pos.le
    rw [mul_add,mul_one,mul_comm (p:ℤ) (K:ℤ)] at hy
    have := Int.emod_lt_of_pos (t+L-1) pos
    unfold b at hl
    omega
  let j : Fin K := ⟨(l-1).toNat,by omega⟩
  refine ⟨j,?_⟩
  have he : (∑ i ∈ S, z i) = -D j := by
    rw [split_sum z]
    simp only [z,Fin.cons_zero,Fin.cons_succ,D]
    have hj : (j.val:ℤ)+1=l := by simp only [j];omega
    rw [hj,←hl]
    by_cases h : 0 ∈ S <;> simp [t,h,B]; ring
  have dn' : (D j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (dn j)
  rw [←sum_div,←Int.cast_sum,he,Int.cast_neg,neg_div,div_self dn',add_neg_cancel]

end ModularCubeCover

open Finset
namespace ModularCubeCover
set_option maxHeartbeats 1400000

/-- A covering by rational affine hyperplanes avoiding the empty set. -/
def Layers {d : ℕ} (p : ℕ) (w : Fin d → ℕ) (m : ℕ) : Prop :=
  ∃ v : Fin m → Fin d → ℚ, ∀ S : Finset (Fin d),
    p ∣ (1 + ∑ i ∈ S, w i) → ∃ j, (1:ℚ) + ∑ i ∈ S, v j i = 0

/-- A family covering every nonempty subset needs at least d layers in total. -/
theorem layer_count {d : ℕ} (P : Finset ℕ) (w : Fin d → ℕ) (m : ℕ → ℕ)
    (hc : ∀ S : Finset (Fin d), S.Nonempty → ∃ p ∈ P, p ∣ 1 + ∑ i ∈ S, w i)
    (hl : ∀ p ∈ P, Layers p w (m p)) : d ≤ ∑ p ∈ P, m p := by
  classical
  let I := Σ p : ↥P, Fin (m p.val)
  let u : I → Fin d → ℚ := fun i => (hl i.1.val i.1.property).choose i.2
  let e := Fintype.equivFin I
  let f : ℕ → Fin d → ℚ := fun n => if h : n < Fintype.card I then u (e.symm ⟨n,h⟩) else 0
  have hcov : ∀ S : Finset (Fin d), S.Nonempty →
      ∃ n ∈ range (Fintype.card I), (1:ℚ) + ∑ i ∈ S, f n i = 0 := by
    intro S hs
    obtain ⟨p,hp,h⟩ := hc S hs
    obtain ⟨j,hj⟩ := (hl p hp).choose_spec S h
    let t : I := ⟨⟨p,hp⟩,j⟩
    refine ⟨(e t).val,mem_range.mpr (e t).isLt,?_⟩
    have ef : f (e t).val = u t := by simp [f,(e t).isLt]
    rw [ef]
    exact hj
  have h := affine_cover _ f hcov
  unfold I at h
  rw [card_range,Fintype.card_sigma] at h
  simpa [Finset.sum_attach] using h

theorem one_layer {d p : ℕ} (w : Fin d → ℕ)
    (h : ∃ v : Fin d → ℚ, ∀ S : Finset (Fin d),
      p ∣ (1 + ∑ i ∈ S, w i) → (1:ℚ) + ∑ i ∈ S, v i = 0) : Layers p w 1 := by
  obtain ⟨v,hv⟩ := h
  exact ⟨fun _ => v,fun S hs => ⟨0,hv S hs⟩⟩

theorem layer_big {d p B : ℕ} (w : Fin d → ℕ) (hp : p.Prime) (hB : B ≤ p)
    (hb : ¬(2^d*B)^2 ≤ (d+1)^(d+1)) : Layers p w 1 := by
  apply one_layer
  apply lift_obstruction hp
  intro M hM
  by_contra! h
  exact hb ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hB.trans h)) 2).trans (binary_det_bound M hM))

theorem layer_perm {d p m : ℕ} (w : Fin d → ℕ) (e : Equiv.Perm (Fin d))
    (h : Layers p (fun i => w (e i)) m) : Layers p w m := by
  obtain ⟨v,hv⟩ := h
  refine ⟨fun j i => v j (e.symm i),?_⟩
  intro S hs
  obtain ⟨j,hj⟩ := hv (S.image e.symm) (by rw [sum_image e.symm.injective.injOn];simpa using hs)
  refine ⟨j,?_⟩
  rwa [sum_image e.symm.injective.injOn] at hj

end ModularCubeCover

open Finset
namespace ModularCubeCover

/-- Center a residue in the interval from -k through k. -/
private def centeredResidue (k a : ℕ) : ℤ :=
  if a ≤ k then a else (a : ℤ) - ((k+1+k : ℕ) : ℤ)

private lemma centeredResidue_dvd {k p : ℕ} (eq : p=k+1+k) (a b : ℕ) :
    (p:ℤ) ∣ (centeredResidue k ((a*b)%p) - a * (b:ℤ)) := by
  have h : (p:ℤ) ∣ ((((a*b)%p : ℕ) : ℤ) - a * (b:ℤ)) := by
    rw [Int.dvd_iff_emod_eq_zero,←Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.natCast_emod,Int.natCast_mul,Int.emod_emod]
  unfold centeredResidue
  split
  · exact h
  · rw [←eq,sub_right_comm]
    exact dvd_sub h (dvd_refl _)

private lemma centeredResidue_total (k : ℕ) :
    ∑ a ∈ range (k+1+k), |centeredResidue k a| = (k:ℤ)*(k+1) := by
  have h1 : ∑ a ∈ range (k+1), |centeredResidue k a| = ∑ a ∈ range (k+1), (a:ℤ) := by
    refine sum_congr rfl ?_
    intro a ha
    have := mem_range.mp ha
    simp [centeredResidue,show a ≤ k by omega]
  have h2 : ∑ a ∈ range k, |centeredResidue k (k+1+a)| = ∑ a ∈ range k, ((k:ℤ) - a) := by
    refine sum_congr rfl ?_
    intro a ha
    have := mem_range.mp ha
    unfold centeredResidue
    split
    · omega
    · rw [abs_of_nonpos (by omega)]
      omega
  rw [sum_range_add,h1,h2,sum_sub_distrib,sum_const,card_range,sum_range_succ,nsmul_eq_mul]
  ring

/-- Multiplication by a nonzero residue permutes the residues modulo a
    prime. A zero weight contributes zero to the same average. -/
private lemma centeredResidue_bound {p k : ℕ} (hp : p.Prime) (eq : p=k+1+k) (b : ℕ) :
    ∑ a ∈ (range p).erase 0, |centeredResidue k ((a*b)%p)| ≤ (k:ℤ)*(k+1) := by
  by_cases hb : p ∣ b
  · have hz (a : ℕ) : (a*b)%p=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hb _)
    simp only [hz,centeredResidue,Nat.zero_le,ite_true,Nat.cast_zero,abs_zero,sum_const_zero]
    positivity
  have hc := hp.coprime_iff_not_dvd.mpr hb
  have inj : Set.InjOn (fun a : ℕ => (a*b)%p) ↑((range p).erase 0) := by
    intro a ha d hd he
    have e : a ≡ d [MOD p] := Nat.ModEq.cancel_right_of_coprime hc he
    rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_erase.mp ha).2),
      Nat.mod_eq_of_lt (mem_range.mp (mem_erase.mp hd).2)] at e
    exact e
  have sub : ((range p).erase 0).image (fun a => (a*b)%p) ⊆ range (k+1+k) := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr ((Nat.mod_lt _ hp.pos).trans_eq eq)
  rw [← sum_image (f:=fun a => |centeredResidue k a|) inj,←centeredResidue_total]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)

/-- Scaled absolute weights with variable dimension and layer count. -/
theorem scale_general {d K p k : ℕ} (hp : p.Prime) (eq : p=k+1+k) (hb : d*(p+1)<4*K*p)
    (w : Fin (d+1) → ℕ) :
    ∃ (a : ℤ) (u : Fin d → ℤ), ¬(p:ℤ) ∣ a ∧
      (∀ i, (p:ℤ) ∣ (u i - a * (w i.succ : ℤ))) ∧ (∑ i, |u i|) < (K:ℤ)*p := by
  let f := fun (a : ℕ) (i : Fin d) => centeredResidue k ((a*w i.succ)%p)
  have avg : (∑ a ∈ (range p).erase 0, ∑ i, |f a i|) <
      ∑ _a ∈ (range p).erase 0, (K:ℤ)*p := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum (s:=univ) (fun i _ => centeredResidue_bound hp eq (w i.succ)))
    rw [sum_const,card_univ,Fintype.card_fin,sum_const,
      card_erase_of_mem (mem_range.mpr hp.pos),card_range,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_sub hp.pos,eq]
    push_cast
    have hki : (0:ℤ) < k := by have := hp.two_le; omega
    have hb' : (d:ℤ)*(p+1)<4*K*p := by exact_mod_cast hb
    rw [eq] at hb'
    push_cast at hb'
    nlinarith only [mul_lt_mul_of_pos_left hb' hki]
  obtain ⟨a,ha,lt⟩ := exists_lt_of_sum_lt avg
  refine ⟨a,f a,?_,fun i => centeredResidue_dvd eq a (w i.succ),lt⟩
  obtain ⟨ne,hm⟩ := mem_erase.mp ha
  intro hd
  exact ne (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp hd) (mem_range.mp hm))

end ModularCubeCover

open Finset
namespace ModularCubeCover
set_option maxHeartbeats 1000000

private def centered {p : ℕ} (x : ZMod p) : ℤ :=
  if 2*x.val ≤ p then x.val else (x.val : ℤ) - (p : ℤ)

private def quadraticWeight {p : ℕ} (x : ZMod p) : ℤ :=
  (x.val : ℤ) * ((p : ℤ) - (x.val : ℤ))

private lemma centered_cast {p : ℕ} [NeZero p] (x : ZMod p) : (centered x : ZMod p) = x := by
  unfold centered
  split <;> simp

private lemma residue_abs (x : ℤ) : |x| = max x (-x) := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,max_eq_left (by omega)]
  · rw [abs_of_nonpos h,max_eq_right (by omega)]

private lemma centered_size {p : ℕ} [NeZero p] (x : ZMod p) : 2*|centered x| ≤ (p:ℤ) := by
  have := x.val_lt
  unfold centered
  split <;> simp only [residue_abs] <;> omega

private lemma quadraticWeight_int {p : ℕ} [NeZero p] (x : ℤ) (hx : |x| ≤ (p:ℤ)) :
    quadraticWeight (x : ZMod p) = (p:ℤ)*|x| - x^2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  unfold quadraticWeight
  rw [ZMod.val_intCast]
  by_cases h : x<0
  · have h' : x % (p:ℤ) = x+p := by
      rw [←Int.add_emod_right x (p:ℤ),Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h',abs_of_neg h]
    ring
  rw [abs_of_nonneg (by omega : 0≤x)]
  rcases hi.eq_or_lt with h'|h'
  · rw [h',Int.emod_self]
    ring
  · rw [Int.emod_eq_of_lt (by omega) h']
    ring

private lemma abs_add_abs_sub (x y : ℤ) : |x+y| + |x-y| = 2*max |x| |y| := by
  simp only [residue_abs]
  omega

/-- The smaller absolute weight is expressed using the four residues
    x, y, x+y and x-y. -/
private lemma centered_max_identity {p : ℕ} [NeZero p] (x y : ZMod p) :
    2*(p:ℤ)*(|centered x| + |centered y| - max |centered x| |centered y|) =
    2*quadraticWeight x + 2*quadraticWeight y - quadraticWeight (x+y) - quadraticWeight (x-y) := by
  have hx := centered_size x
  have hy := centered_size y
  have h₁ := quadraticWeight_int (p:=p) (centered x) (by omega)
  have h₂ := quadraticWeight_int (p:=p) (centered y) (by omega)
  have h₃ := quadraticWeight_int (p:=p) (centered x+centered y)
    ((abs_add_le _ _).trans (by omega))
  have h₄ := quadraticWeight_int (p:=p) (centered x-centered y)
    (by rw [sub_eq_add_neg]; apply (abs_add_le _ _).trans; rw [abs_neg]; omega)
  simp only [Int.cast_add,Int.cast_sub,centered_cast] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  have key : |centered x-centered y| = 2*max |centered x| |centered y| - |centered x+centered y| := by
    have := abs_add_abs_sub (centered x) (centered y)
    omega
  rw [key]
  ring

private lemma residue_valsum (p : ℕ) [NeZero p] (f : ℕ → ℤ) :
    ∑ x : ZMod p, f x.val = ∑ a ∈ range p, f a := by
  have img : univ.image (ZMod.val (n:=p)) = range p := by
    have sub : univ.image (ZMod.val (n:=p)) ⊆ range p := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr x.val_lt
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ (ZMod.val_injective p),card_range,card_univ,ZMod.card]
  rw [←img,sum_image (ZMod.val_injective p).injOn]

private lemma residue_sum_c {p : ℕ} [NeZero p] (ho : Odd p) :
    4*(∑ x : ZMod p, |centered x|) = (p:ℤ)^2 - 1 := by
  obtain ⟨k,hk⟩ := ho
  have eq : p=k+1+k := by omega
  let C : ℕ → ℤ := fun a => |if 2*a ≤ p then (a:ℤ) else (a:ℤ)-p|
  change 4*(∑ x : ZMod p, C x.val) = _
  rw [residue_valsum]
  have h1 : ∑ a ∈ range (k+1), C a = ∑ a ∈ range (k+1), (a:ℤ) := by
    refine sum_congr rfl ?_
    intro a ha
    have := mem_range.mp ha
    simp [C,show 2*a ≤ p by omega]
  have h2 : ∑ a ∈ range k, C (k+1+a) = ∑ a ∈ range k, ((k:ℤ) - a) := by
    refine sum_congr rfl ?_
    intro a ha
    have := mem_range.mp ha
    unfold C
    split
    · omega
    · rw [abs_of_nonpos (by omega)]
      omega
  rw [eq,sum_range_add,h1,h2,sum_sub_distrib,sum_const,card_range,sum_range_succ,nsmul_eq_mul]
  push_cast
  ring

private lemma residue_sq (n : ℕ) :
    2*(∑ i ∈ range n, (i:ℤ)) = (n:ℤ)*(n-1) ∧
    6*(∑ i ∈ range n, (i:ℤ)^2) = (n:ℤ)*(n-1)*(2*n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    push_cast
    constructor <;> nlinarith [ih.1,ih.2]

private lemma residue_sum_f (p : ℕ) [NeZero p] :
    6*(∑ x : ZMod p, quadraticWeight x) = (p:ℤ)*(p^2-1) := by
  let f := fun i : ℕ => (i:ℤ)*((p:ℤ)-i)
  change 6*(∑ x : ZMod p, f x.val) = _
  rw [residue_valsum]
  have e (i : ℕ) : f i = (p:ℤ)*i - (i:ℤ)^2 := by unfold f;ring
  simp_rw [e]
  rw [sum_sub_distrib,←mul_sum]
  obtain ⟨h1,h2⟩ := residue_sq p
  linear_combination 3*(p:ℤ)*h1 - h2

private lemma residue_perm {p : ℕ} [Fact p.Prime] (f : ZMod p → ℤ) {x : ZMod p} (h : x ≠ 0) :
    ∑ a : ZMod p, f (a*x) = ∑ a : ZMod p, f a :=
  Equiv.sum_comp (Equiv.mulRight₀ x h) f

/-- If two nonzero weights are distinct up to sign, the larger centered
    absolute value has average (p+1)/3 over the nonzero multipliers. -/
private lemma residue_mean {p : ℕ} [Fact p.Prime] (ho : Odd p) {x y : ZMod p}
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : x+y ≠ 0) (hs : x-y ≠ 0) :
    3*(∑ a : ZMod p, max |centered (a*x)| |centered (a*y)|) = (p:ℤ)^2 - 1 := by
  have e (a : ZMod p) := centered_max_identity (a*x) (a*y)
  have et := sum_congr (s₁:=univ) rfl (fun a _ => e a)
  have fx : ∑ a : ZMod p, |centered (a*x)| = ∑ a : ZMod p, |centered a| :=
    residue_perm (fun z => |centered z|) hx
  have fy : ∑ a : ZMod p, |centered (a*y)| = ∑ a : ZMod p, |centered a| :=
    residue_perm (fun z => |centered z|) hy
  have e1 (a : ZMod p) : a*x+a*y=a*(x+y) := (mul_add _ _ _).symm
  have e2 (a : ZMod p) : a*x-a*y=a*(x-y) := (mul_sub _ _ _).symm
  simp only [e1,e2,←mul_sum,sum_add_distrib,sum_sub_distrib,fx,fy,residue_perm quadraticWeight hx,
    residue_perm quadraticWeight hy,residue_perm quadraticWeight ha,residue_perm quadraticWeight hs] at et
  have hp := (Fact.out : p.Prime).pos
  apply mul_left_cancel₀ (show 2*(p:ℤ) ≠ 0 by omega)
  linear_combination -3*et + 3*(p:ℤ)*(residue_sum_c ho) - residue_sum_f p

private lemma residue_goodpair {p : ℕ} [Fact p.Prime] (hl : 43 ≤ p)
    (v : Fin 13 → ZMod p) (i j : Fin 13)
    (hx : v i ≠ 0) (hy : v j ≠ 0) (ha : v i+v j ≠ 0) (hs : v i-v j ≠ 0) :
    ∃ (a : ZMod p) (r : Fin 13), a ≠ 0 ∧
      (∑ k, |centered (a*v k)|) - |centered (a*v r)| < (3:ℤ)*p := by
  have hp := (Fact.out : p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  let f : ZMod p → ℤ := fun a => (∑ k, |centered (a*v k)|) -
    max |centered (a*v i)| |centered (a*v j)|
  have h0 : f 0=0 := by simp [f,centered]
  have bound (k : Fin 13) : (∑ a : ZMod p, |centered (a*v k)|) ≤ ∑ a : ZMod p, |centered a| := by
    by_cases hz : v k = 0
    · simp only [hz,mul_zero,show centered (0 : ZMod p)=0 by simp [centered],abs_zero,sum_const_zero]
      exact sum_nonneg (fun a _ => abs_nonneg _)
    · exact (residue_perm (fun z => |centered z|) hz).le
  have total := sum_le_sum (s:=univ) (fun k _ => bound k)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have avg : ∑ a ∈ (univ.erase 0 : Finset (ZMod p)), f a <
      ∑ _a ∈ (univ.erase 0 : Finset (ZMod p)), (3:ℤ)*p := by
    rw [sum_erase _ h0,sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
      nsmul_eq_mul,Nat.cast_sub hp.pos]
    unfold f
    rw [sum_sub_distrib,sum_comm]
    have hM := residue_mean ho hx hy ha hs
    have hC := residue_sum_c ho
    have s : 0 < ((p:ℤ)-1)*((p:ℤ)-35) := mul_pos (by omega) (by omega)
    push_cast at total ⊢
    nlinarith only [total,hM,hC,s]
  obtain ⟨a,ha',ht⟩ := exists_lt_of_sum_lt avg
  have nz := (mem_erase.mp ha').1
  unfold f at ht
  rcases le_total |centered (a*v i)| |centered (a*v j)| with h|h
  · rw [max_eq_right h] at ht
    exact ⟨a,j,nz,ht⟩
  · rw [max_eq_left h] at ht
    exact ⟨a,i,nz,ht⟩

/-- When all nonzero weights coincide up to sign, normalize them to ±1. -/
private lemma residue_choose {p : ℕ} [Fact p.Prime] (hl : 43 ≤ p) (v : Fin 13 → ZMod p) :
    ∃ (a : ZMod p) (r : Fin 13), a ≠ 0 ∧
      (∑ k, |centered (a*v k)|) - |centered (a*v r)| < (3:ℤ)*p := by
  by_cases hpair : ∃ i j, v i ≠ 0 ∧ v j ≠ 0 ∧ v i+v j ≠ 0 ∧ v i-v j ≠ 0
  · obtain ⟨i,j,hx,hy,ha,hs⟩ := hpair
    exact residue_goodpair hl v i j hx hy ha hs
  have norm : ∃ a : ZMod p, a ≠ 0 ∧ ∀ k, a*v k=0 ∨ a*v k=1 ∨ a*v k= -1 := by
    by_cases h : ∃ i, v i ≠ 0
    · obtain ⟨i,hi⟩ := h
      refine ⟨(v i)⁻¹,inv_ne_zero hi,?_⟩
      intro k
      by_cases hk : v k = 0
      · exact Or.inl (by rw [hk,mul_zero])
      right
      by_cases hs : v i-v k = 0
      · exact Or.inl (by rw [←sub_eq_zero.mp hs,inv_mul_cancel₀ hi])
      have ha : v i+v k = 0 := by_contra fun h' => hpair ⟨i,k,hi,hk,h',hs⟩
      have he : v k = -v i := eq_neg_of_add_eq_zero_left (by rw [add_comm,ha])
      exact Or.inr (by rw [he,mul_neg,inv_mul_cancel₀ hi])
    · push Not at h
      exact ⟨1,one_ne_zero,fun k => Or.inl (by rw [h k,mul_zero])⟩
  obtain ⟨a,ha,hm⟩ := norm
  have hb (k : Fin 13) : |centered (a*v k)| ≤ (1:ℤ) := by
    let : Fact (1 < p) := ⟨by omega⟩
    rcases hm k with h|h|h
    · simp [h,centered]
    · rw [h,centered,ZMod.val_one]
      split <;> simp only [residue_abs] <;> omega
    · let : NeZero (1 : ZMod p) := ⟨one_ne_zero⟩
      rw [h,centered,ZMod.val_neg_of_ne_zero,ZMod.val_one]
      split <;> simp only [residue_abs] <;> omega
  have ht := sum_le_sum (s:=univ) (fun k _ => hb k)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  refine ⟨a,0,ha,?_⟩
  have := abs_nonneg (centered (a*v 0))
  omega

/-- Choose a nonzero multiplier and move one omitted coordinate to the
    front. The other twelve centered representatives have total absolute
    weight less than three moduli. -/
theorem thirteen_scale {p : ℕ} (hp : p.Prime) (hl : 43 ≤ p) (w : Fin 13 → ℕ) :
    ∃ (e : Equiv.Perm (Fin 13)) (a : ℤ) (u : Fin 12 → ℤ), ¬(p:ℤ) ∣ a ∧
      (∀ i, (p:ℤ) ∣ (u i - a * (w (e i.succ) : ℤ))) ∧ (∑ i, |u i|) < (3:ℤ)*p := by
  let : Fact p.Prime := ⟨hp⟩
  let v : Fin 13 → ZMod p := fun i => w i
  obtain ⟨a,r,ha,hs⟩ := residue_choose hl v
  let e : Equiv.Perm (Fin 13) := Equiv.swap 0 r
  let g : Fin 13 → ℤ := fun i => |centered (a*v i)|
  have total := Equiv.sum_comp e g
  rw [Fin.sum_univ_succ,show e 0=r from Equiv.swap_apply_left _ _] at total
  refine ⟨e,(a.val:ℤ),fun i => centered (a*v (e i.succ)),?_,?_,?_⟩
  · intro hd
    apply ha
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    simpa using eq
  · intro i
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,centered_cast,Int.cast_mul,
      Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact sub_self _
  · change (∑ i : Fin 12, g (e i.succ)) < _
    change (∑ k, g k) - g r < _ at hs
    omega

end ModularCubeCover

open Finset
namespace ModularCubeCover
set_option maxHeartbeats 1200000

/-- For d+1 coordinates, one can ignore a coordinate during averaging.
    A large prime only needs one layer by the determinant bound. -/
def layerCost (d p : ℕ) : ℕ :=
  if (d+2)^(d+2) < (2^(d+1)*p)^2 then 1 else d*(p+1)/(4*p)+1

theorem layer_cost_bound {d p : ℕ} (w : Fin (d+1) → ℕ) (hp : p.Prime) (h3 : 3<p) :
    Layers p w (layerCost d p) := by
  unfold layerCost
  split
  · rename_i h
    exact layer_big w hp (le_refl p) h.not_ge
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have hb : d*(p+1) < 4*(d*(p+1)/(4*p)+1)*p := by
    rw [mul_right_comm 4 _ p]
    exact Nat.lt_mul_div_succ _ (by omega : 0<4*p)
  exact layers_of_scaled_weights w hp.pos (scale_general hp (by omega : p=k+1+k) hb w)

end ModularCubeCover

namespace ModularCubeCover

/-- Three affine layers suffice in dimension thirteen for every prime at least 43. -/
theorem three_layers {p : ℕ} (hp : p.Prime) (hl : 43 ≤ p) (w : Fin 13 → ℕ) :
    Layers p w 3 := by
  obtain ⟨e,h⟩ := thirteen_scale hp hl w
  exact layer_perm w e (layers_of_scaled_weights (K:=3) _ hp.pos h)

end ModularCubeCover

namespace ModularCubeCover
open Finset

/-- A sufficient layer count for prime p in dimension d+1. The special
    thirteen-dimensional estimate improves the general averaging bound. -/
def cost (d p : ℕ) : ℕ :=
  if d = 12 ∧ 43 ≤ p ∧ p < 12868 then 3 else layerCost d p

theorem layers_of_cost {d p : ℕ} (hp : p.Prime) (h3 : 3 < p) (w : Fin (d+1) → ℕ) :
    Layers p w (cost d p) := by
  unfold cost
  split
  · rename_i h
    obtain ⟨rfl,hl,_⟩ := h
    exact three_layers hp hl w
  · exact layer_cost_bound w hp h3

/-- If the total layer count is smaller than the number of weights, some
    nonempty subset simultaneously avoids the congruence -1 at every prime. -/
theorem exists_avoiding_subset {d : ℕ} (w : Fin (d+1) → ℕ)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (∑ p ∈ P, cost d p) < d+1) :
    ∃ S : Finset (Fin (d+1)), S.Nonempty ∧ ∀ p ∈ P, ¬ p ∣ 1 + ∑ i ∈ S, w i := by
  by_contra! hb
  exact h.not_ge (layer_count P w (cost d) hb fun p hm =>
    layers_of_cost (hp p hm).1 (hp p hm).2 w)

/-- Coprimality form of the subset theorem for a positive modulus whose
    prime divisors all exceed three. Multiplicities do not affect the bound. -/
theorem exists_coprime_subset {d N : ℕ} (w : Fin (d+1) → ℕ)
    (hN : 0 < N) (hp : ∀ p ∈ N.primeFactors, 3 < p)
    (h : (∑ p ∈ N.primeFactors, cost d p) < d+1) :
    ∃ S : Finset (Fin (d+1)), S.Nonempty ∧ Nat.Coprime N (1 + ∑ i ∈ S, w i) := by
  obtain ⟨S,hs,ok⟩ := exists_avoiding_subset w N.primeFactors
    (fun p hm => ⟨(Nat.mem_primeFactors.mp hm).1,hp p hm⟩) h
  refine ⟨S,hs,?_⟩
  by_contra bad
  obtain ⟨p,hp',hn,hv⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact ok p (Nat.mem_primeFactors.mpr ⟨hp',hn,hN.ne'⟩) hv

end ModularCubeCover
