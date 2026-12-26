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
# Two finite certificates in integer arithmetic

* A row transformation of a bordered sign matrix gives an explicit bound
  on determinants of 12 by 12 zero-one matrices.
* A period certificate proves coprimality with 2^r + 2 simultaneously for
  all positive multiples r of six.
-/

@[expose] public section

namespace FiniteCertificates

open Matrix Finset
set_option maxHeartbeats 2600000

/-- The determinant of a positive definite integral matrix is bounded by the first
    diagonal entry times the determinant of the trailing principal minor. -/
private lemma principalBound {k : ℕ} (N : Matrix (Fin (k+1)) (Fin (k+1)) ℤ)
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
    simpa [he,hv] using h
  exact le_of_mul_le_mul_right (by rwa [mul_assoc]) hN.det_pos

private lemma gramBound {k : ℕ} (N : Matrix (Fin k) (Fin k) ℤ) (hN : N.PosDef)
    (b : ℤ) (h : ∀ i, N i i ≤ b) : N.det ≤ b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hM := hN.submatrix (Fin.succ_injective k)
    have hh := ih _ hM (fun i => h i.succ)
    refine (principalBound N hN).trans ?_
    rw [pow_succ']
    exact mul_le_mul (h 0) hh hM.det_pos.le (hN.diag_pos.le.trans (h 0))

private abbrev SignMatrix := Matrix (Fin 13) (Fin 13) ℤ

private theorem gram13 (A : SignMatrix) (k b : ℤ)
    (hz : A.det ≠ 0) (h0 : A 0 ⬝ᵥ A 0 ≤ 13) (h1 : A 1 ⬝ᵥ A 1 ≤ k)
    (hh : ∀ i, i≠0 → i≠1 → A i ⬝ᵥ A i ≤ b) :
    A.det^2 ≤ 13*(k*b^11) := by
  let G := Aᵀᴴ * Aᵀ
  have hg : G.PosDef := PosDef.conjTranspose_mul_self Aᵀ
    (mulVec_injective_of_det_ne_zero (by rwa [det_transpose]))
  have hd : G.det = A.det^2 := by
    simp only [G,det_mul,det_conjTranspose,star_trivial,det_transpose,pow_two]
  have diag (i : Fin 13) : G i i = A i ⬝ᵥ A i := by simp [G,Matrix.mul_apply,dotProduct]
  let H := G.submatrix (Fin.succ : Fin 12 → Fin 13) Fin.succ
  have hH : H.PosDef := hg.submatrix (Fin.succ_injective 12)
  let K := H.submatrix (Fin.succ : Fin 11 → Fin 12) Fin.succ
  have hK : K.PosDef := hH.submatrix (Fin.succ_injective 11)
  have d0 : G 0 0 ≤ 13 := (diag 0).le.trans h0
  have d1 : H 0 0 ≤ k := (diag 1).le.trans h1
  have d (i : Fin 11) : K i i ≤ b := by
    apply (diag i.succ.succ).le.trans
    apply hh _ (Fin.succ_ne_zero _)
    exact fun he => Fin.succ_ne_zero i (Fin.succ_injective 12 (show i.succ.succ = (0 : Fin 12).succ from he))
  rw [←hd]
  refine (principalBound G hg).trans (mul_le_mul d0 ?_ hH.det_pos.le (by decide))
  exact (principalBound H hH).trans (mul_le_mul d1 (gramBound K hK b d) hK.det_pos.le (hH.diag_pos.le.trans d1))

private theorem signRowFacts (A : SignMatrix) (ha : ∀ i j, A i j = 1 ∨ A i j = -1) (i j : Fin 13) :
    A i ⬝ᵥ A i = 13 ∧ A i ⬝ᵥ A j ≠ 0 := by
  have h (k : Fin 13) : A i k * A i k = 1 := by
    rcases ha i k with h|h <;> rw [h] <;> decide
  constructor
  · simp [dotProduct,h]
  have he : (2:ℤ) ∣ (A i ⬝ᵥ A j)+13 := by
    have ht : (13:ℤ)=∑ _ : Fin 13, (1:ℤ) := by simp
    unfold dotProduct
    rw [ht,←sum_add_distrib]
    apply dvd_sum
    intro k _
    rcases ha i k with h|h <;> rcases ha j k with g|g <;> rw [h,g] <;> decide
  omega

private theorem updateRows (A : SignMatrix) (a b : Fin 13 → ℤ)
    (s : Finset (Fin 13)) (h0 : 0 ∉ s) (h1 : 1 ∉ s) :
    ∃ N : SignMatrix, N.det=16^s.card*A.det ∧ N 0=A 0 ∧ N 1=A 1 ∧
      ∀ i ∈ s, N i=(16:ℤ) • A i + (a i • A 0 + b i • A 1) := by
  let R (S : Finset (Fin 13)) : SignMatrix := Matrix.of fun i =>
    if i ∈ S then (16:ℤ) • A i + (a i • A 0 + b i • A 1) else A i
  have he (S : Finset (Fin 13)) (h : S ⊆ s) : (R S).det=16^S.card*A.det := by
    induction S using Finset.induction_on with
    | empty =>
      have hr : R ∅=A := by ext i j;simp [R]
      simp [hr]
    | @insert i T hi ih =>
      have hi0 : 0≠i := fun e => h0 (e.symm ▸ h (mem_insert_self i T))
      have hi1 : 1≠i := fun e => h1 (e.symm ▸ h (mem_insert_self i T))
      have ht : T ⊆ s := (subset_insert _ _).trans h
      have ht0 : 0 ∉ T := fun E => h0 (ht E)
      have ht1 : 1 ∉ T := fun E => h1 (ht E)
      have hu : R (insert i T)=(R T).updateRow i
          ((16:ℤ) • R T i + (a i • R T 0 + b i • R T 1)) := by
        ext j k
        by_cases hj : j=i
        · subst j
          rw [updateRow_self]
          simp [R,hi,ht0,ht1]
        rw [updateRow_ne hj]
        simp [R,hj]
      rw [hu,det_updateRow_add,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,
          det_updateRow_smul,det_updateRow_eq_zero hi0,det_updateRow_smul,det_updateRow_eq_zero hi1,
          ih ht,card_insert_of_notMem hi,pow_succ']
      ring
  refine ⟨R s,he _ (Subset.refl _),by ext j; simp [R,h0],by ext j; simp [R,h1],?_⟩
  intro i hi
  ext j; simp [R,hi]

private def direction (t : ℤ) := if t < 0 then (1:ℤ) else -1

private theorem shortenTwo (x y z : Fin 13 → ℤ) (hx : x ⬝ᵥ x = 13)
    (hy : y ⬝ᵥ y=13) (hz : z ⬝ᵥ z=13) (hx1 : x ⬝ᵥ y ≠ 0) (hx2 : x ⬝ᵥ z ≠ 0)
    (hu : |y ⬝ᵥ z| ≤ 3) :
    let v := (16:ℤ) • x + (direction (x ⬝ᵥ y) • y + direction (x ⬝ᵥ z) • z)
    v ⬝ᵥ v ≤ 3296 := by
  rw [abs_le] at hu
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hx,hy,hz,dotProduct_comm y x,dotProduct_comm z x,dotProduct_comm z y,direction]
  split_ifs <;> omega

private theorem shortenOne (x y : Fin 13 → ℤ) (hx : x ⬝ᵥ x = 13) (hy : y ⬝ᵥ y=13)
    (hu : 3 < |x ⬝ᵥ y|) :
    let v := (13:ℤ) • x + (4*direction (x ⬝ᵥ y)) • y
    v ⬝ᵥ v ≤ 1989 := by
  rw [lt_abs] at hu
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hx,hy,dotProduct_comm y x,direction]
  split_ifs <;> omega

/-- For small inner products shorten eleven rows, otherwise shorten one. -/
private theorem signMatrixBound (A : SignMatrix) (ha : ∀ i j, A i j=1 ∨ A i j= -1) :
    A.det^2 < (4096*4051:ℤ)^2 := by
  by_cases hz : A.det=0
  · rw [hz]
    decide
  have norm (i : Fin 13) := (signRowFacts A ha i i).1
  rcases le_or_gt |A 0 ⬝ᵥ A 1| 3 with hu|hu
  · let s := (univ.erase (0:Fin 13)).erase 1
    let a (i : Fin 13) := direction (A i ⬝ᵥ A 0)
    let b (i : Fin 13) := direction (A i ⬝ᵥ A 1)
    obtain ⟨N,hd,h0,h1,hh⟩ := updateRows A a b s (by simp [s]) (by simp [s])
    have hs : s.card=11 := by decide +kernel
    rw [hs] at hd
    have hn : N.det≠0 := by rw [hd]; exact mul_ne_zero (by decide) hz
    have h := gram13 N 13 3296 hn (by rw [h0,norm]) (by rw [h1,norm]) (by
      intro i hi hj
      rw [hh i (by simp [s,hi,hj])]
      exact shortenTwo _ _ _ (norm i) (norm 0) (norm 1) (signRowFacts A ha i 0).2
        (signRowFacts A ha i 1).2 hu)
    rw [hd,mul_pow] at h
    by_contra! bad
    have H := mul_le_mul_of_nonneg_left bad (show (0:ℤ) ≤ (16^11)^2 by decide)
    exact (by decide : ¬((16^11)^2*(4096*4051:ℤ)^2 ≤ 13*(13*3296^11))) (H.trans h)
  let N := A.updateRow 1 ((13:ℤ) • A 1 + (4*direction (A 1 ⬝ᵥ A 0)) • A 0)
  have hd : N.det=13*A.det := by
    unfold N
    rw [det_updateRow_add,det_updateRow_smul,updateRow_eq_self,det_updateRow_smul,
      det_updateRow_eq_zero (by decide : (0:Fin 13)≠1), mul_zero, add_zero]
  have hn : N.det≠0 := by rw [hd]; exact mul_ne_zero (by decide) hz
  have h := gram13 N 1989 13 hn (by
    unfold N
    rw [updateRow_ne (by decide : (0:Fin 13) ≠ 1),norm]) (by
    unfold N
    rw [updateRow_self]
    exact shortenOne _ _ (norm 1) (norm 0) (by rwa [dotProduct_comm])) (by
    intro i _ hj
    unfold N
    rw [updateRow_ne hj,norm])
  rw [hd,mul_pow] at h
  by_contra! bad
  have H := mul_le_mul_of_nonneg_left bad (show (0:ℤ) ≤ 13^2 by decide)
  exact (by decide : ¬(13^2*(4096*4051:ℤ)^2 ≤ 13*(1989*13^11))) (H.trans h)

/-- Integer determinant bound for the twelve-dimensional face. -/
theorem binary_det_lt (M : Matrix (Fin 12) (Fin 12) ℤ)
    (hM : ∀ i j, M i j=0 ∨ M i j=1) : M.det.natAbs < 4051 := by
  let B : Matrix Unit (Fin 12) ℤ := Matrix.of (fun _ _ => 1)
  let C : Matrix (Fin 12) Unit ℤ := Matrix.of (fun _ _ => 1)
  let D : Matrix (Fin 12) (Fin 12) ℤ := C * B + (-2 : ℤ) • M
  let N := fromBlocks (1 : Matrix Unit Unit ℤ) B C D
  have hn : ∀ i j, N i j = 1 ∨ N i j = -1 := by
    rintro (⟨⟩|i) (⟨⟩|j)
    · simp [N]
    · simp [N,B]
    · simp [N,C]
    change D i j = 1 ∨ D i j = -1
    simp only [D, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases hM i j with h|h <;> norm_num [B,C,Matrix.mul_apply,h]
  have hd : N.det = (-2 : ℤ)^12 * M.det := by
    unfold N D
    rw [det_fromBlocks_one₁₁,add_sub_cancel_left,det_smul,Fintype.card_fin]
  let e : Fin 13 ≃ (Unit ⊕ Fin 12) := Fintype.equivOfCardEq (by simp)
  have hs := signMatrixBound (N.submatrix e e) (fun i j => hn (e i) (e j))
  rw [det_submatrix_equiv_self,hd,mul_pow,show ((-2:ℤ)^12)^2 = 4096^2 by decide,
    ←Int.natAbs_sq M.det] at hs
  by_contra! h
  have hm : (4051:ℤ) ≤ (M.det.natAbs:ℤ) := by exact_mod_cast h
  have hh := pow_le_pow_left₀ (show (0:ℤ) ≤4051 by decide) hm 2
  rw [mul_pow (4096:ℤ) 4051] at hs
  exact hs.not_ge (mul_le_mul_of_nonneg_left hh (by decide))

/-- A nonzero determinant stays nonzero modulo every modulus at least 4051. -/
theorem det_nonzero_mod {q : ℕ} (hq : 4051 ≤ q) (M : Matrix (Fin 12) (Fin 12) ℤ)
    (hM : ∀ i j, M i j=0 ∨ M i j=1) (hn : M.det ≠ 0) :
    ¬ q ∣ M.det.natAbs := by
  intro hd
  exact (binary_det_lt M hM).not_ge (hq.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd))


set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

/-- Repeated squaring with an explicit recursion budget. -/
def powMod : ℕ → ℕ → ℕ → ℕ
  | 0, t, m => 2^t % m
  | h+1, t, m => ((powMod h (t/2) m)^2 * 2^(t%2)) % m

private theorem powMod_eq (h t m : ℕ) : powMod h t m = 2^t % m := by
  induction h generalizing t with
  | zero => rfl
  | succ h ih =>
    rw [powMod,ih]
    have hm : 2^(t/2) % m ≡ 2^(t/2) [MOD m] := Nat.mod_mod _ _
    have hn := (hm.pow 2).mul_right (2^(t%2))
    rw [←pow_mul,←pow_add,show t/2*2+t%2=t by omega] at hn
    exact hn

/-- Check the odd modulus, a period witness, and the final gcd. -/
def checkPeriod (k m w : ℕ) : Bool :=
  decide (¬ 2 ∣ k) && decide (w%2=1) && decide (m ∣ 6^64*w) &&
    decide (powMod 50 m k = 1%k) && decide (Nat.gcd (powMod 50 w k + 1) k=1)

/-- A period of 2 and its part coprime to 6 certify a whole family of exponents. -/
theorem coprime_pow_add_two {k m w r : ℕ} (hr : 0<r) (h6 : r%6=0) (hc : checkPeriod k m w=true) :
    (2^r+2).Coprime k := by
  simp only [checkPeriod,powMod_eq,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hk,hw⟩,hdiv⟩,hm⟩,hg⟩ := hc
  have hcop : (2^w+1).Coprime k := by
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec]
    rwa [Nat.gcd_comm,Nat.gcd_rec,Nat.mod_add_mod] at hg
  apply Nat.coprime_of_dvd
  intro p hp hd hpk
  have h2 : ¬ p ∣ 2 := fun d =>
    hk (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d) ▸ hpk)
  have hf : p ∣ 2^(r-1)+1 := by
    apply (hp.coprime_iff_not_dvd.mpr h2).dvd_of_dvd_mul_left
    rwa [mul_add,←pow_succ',Nat.sub_add_cancel hr,mul_one]
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hx : (2:ZMod p)^(r-1) + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr hf
  have hy : (-(2:ZMod p))^(r-1) = 1 := by
    rw [(show Odd (r-1) by rw [Nat.odd_iff];omega).neg_pow,
      eq_neg_of_add_eq_zero_left hx,neg_neg]
  have hm' : (2:ZMod p)^m=1 := by
    have h := (show 2^m ≡ 1 [MOD k] from hm).of_dvd hpk
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
  have ha : ((-(2:ZMod p))^w)^(6^64) = 1 := by
    have hev : Even (6^64*w) := (show Even ((6:ℕ)^64) by decide).mul_right w
    rw [←pow_mul,mul_comm,hev.neg_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hm').trans hdiv)
  have hb : ((-(2:ZMod p))^w)^(r-1) = 1 := by
    rw [←pow_mul,mul_comm,pow_mul,hy,one_pow]
  have hc6 : Nat.Coprime 6 (r-1) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show (r-1)%6=5 by omega]
    decide
  have hu := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  rw [(hc6.pow_left 64).gcd_eq_one] at hu
  have hh := orderOf_dvd_iff_pow_eq_one.mp hu
  rw [pow_one,(Nat.odd_iff.mpr hw).neg_pow] at hh
  have hv : p ∣ 2^w+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [neg_eq_iff_eq_neg.mp hh,neg_add_cancel]
  exact (hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hpk).symm) hv

end FiniteCertificates
