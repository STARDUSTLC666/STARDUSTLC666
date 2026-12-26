import FiniteCertificates

open FiniteCertificates

example (M : Matrix (Fin 12) (Fin 12) ℤ)
    (entries : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M.det.natAbs ≤ 4050 :=
  Nat.le_of_lt_succ (binary_det_lt M entries)

example (M : Matrix (Fin 12) (Fin 12) ℤ)
    (entries : ∀ i j, M i j = 0 ∨ M i j = 1) (h : M.det ≠ 0) :
    ¬ 4096 ∣ M.det.natAbs :=
  det_nonzero_mod (by decide) M entries h

example (r : ℕ) (pos : 0 < r) (multiple : r % 6 = 0) :
    Nat.Coprime (2^r+2) 29 :=
  coprime_pow_add_two (m:=28) (w:=7) pos multiple (by decide +kernel)

example (r : ℕ) (pos : 0 < r) (multiple : r % 6 = 0) :
    Nat.Coprime (2^r+2) 1594325 :=
  coprime_pow_add_two (m:=318860) (w:=79715) pos multiple (by decide +kernel)

example : checkPeriod 11 10 5 = false := by decide +kernel

#print axioms FiniteCertificates.binary_det_lt
#print axioms FiniteCertificates.det_nonzero_mod
#print axioms FiniteCertificates.coprime_pow_add_two
