import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace MILO.SectorCompuesto8174

/-- Una proyección no unitaria con cociente divisor de a es demasiado pequeña. -/
theorem exclusion_impar_por_cociente (p a A n X V J : ℕ)
    (hp : 73 ≤ p) (ha : 3 ≤ a) (hn : n < A) (hH : A ^ 2 + n ^ 2 = p ^ a)
    (hX : A ≤ X) (hfactor : X = V * J) (hv : V ^ 2 ≤ 2 * p) (hj : J ≤ a) : False := by
  have hpow : ∀ k : ℕ, 3 ≤ k → 4 * k ^ 2 * p < p ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => nlinarith [Nat.mul_le_mul_right p (show 73 ^ 2 ≤ p ^ 2 by nlinarith)]
    | succ k hk ih =>
      rw [pow_succ]
      have hstep : 4 * (k + 1) ^ 2 ≤ 4 * k ^ 2 * p := by
        nlinarith [Nat.mul_le_mul_left (4 * k ^ 2) hp]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right p hstep)
        (Nat.mul_lt_mul_of_pos_right ih (by omega))
  have hbound : X ^ 2 ≤ 2 * p * a ^ 2 := by
    rw [hfactor, mul_pow]
    exact Nat.mul_le_mul hv (Nat.pow_le_pow_left hj 2)
  nlinarith [hpow a ha]

/-- Partes real e imaginaria de la potencia de exponente 2j+1. -/
def impar (x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (x, y)
  | j + 1 =>
    let w := impar x y j
    (w.1 * (x ^ 2 - y ^ 2) - w.2 * (2 * x * y), w.1 * (2 * x * y) + w.2 * (x ^ 2 - y ^ 2))

/-- Expansión exacta al orden que controla incluso el primo ramificado en t. -/
theorem expansion_impar (x y : ℤ) (j : ℕ) :
    ∃ r s : ℤ, (impar x y j).1 = x * ((2 * (j : ℤ) + 1) * (-y ^ 2) ^ j + x ^ 2 * r) ∧
      (impar x y j).2 = y * (-y ^ 2) ^ j + x ^ 2 * s := by
  induction j with
  | zero => exact ⟨0, 0, by simp [impar], by simp [impar]⟩
  | succ j ih =>
    obtain ⟨r, s, hr, hs⟩ := ih
    let b := (-y ^ 2) ^ j
    let c := (2 * (j : ℤ) + 1) * b
    refine ⟨c + r * (x ^ 2 - y ^ 2) - 2 * y * s, 2 * y * (c + x ^ 2 * r) + y * b + s * (x ^ 2 - y ^ 2), ?_, ?_⟩
    · simp only [impar, hr, hs, Nat.cast_succ, pow_succ (-y ^ 2) j, c, b]
      ring
    · simp only [impar, hr, hs, pow_succ (-y ^ 2) j, c, b]
      ring

/-- Si J divide una potencia de q, la congruencia de segundo orden fuerza J=1 o J=t. -/
theorem cociente_proyeccion (q t J e : ℕ) (w b : ℤ)
    (hq : q.Prime) (ht : t.Prime) (hj : J ∣ q ^ e)
    (hw : ¬ (q : ℤ) ∣ w) (hc : (q : ℤ) ^ 2 ∣ b * J - (t : ℤ) * w) :
    J = 1 ∨ J = t := by
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp hj
  have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  push_cast at hc
  cases k with
  | zero => exact Or.inl (by simp)
  | succ k =>
    have hd : (q : ℤ) ∣ (t : ℤ) * w := by
      have h1 : (q : ℤ) ∣ b * (q : ℤ) ^ (k + 1) :=
        dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero k)) _
      have h2 := dvd_trans (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)) hc
      simpa using Int.dvd_sub h1 h2
    have hqt : q ∣ t := by exact_mod_cast (hprime.dvd_or_dvd hd).resolve_right hw
    have heq := (Nat.prime_dvd_prime_iff_eq hq ht).mp hqt
    subst t
    cases k with
    | zero => exact Or.inr (by simp)
    | succ k =>
      have hd2 : (q : ℤ) ^ 2 ∣ b * (q : ℤ) ^ (k + 1 + 1) :=
        dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
      have hw2 : (q : ℤ) ^ 2 ∣ (q : ℤ) * w := by simpa using Int.dvd_sub hd2 hc
      rw [sq] at hw2
      exact False.elim (hw ((mul_dvd_mul_iff_left hprime.ne_zero).mp hw2))

/-- Elimina de una vez toda proyección no unitaria de exponente primo impar. -/
theorem exclusion_desde_proyeccion (q e j P0 A n J : ℕ) (u v b : ℤ)
    (hq : q.Prime) (ht : (2 * j + 1).Prime) (ht3 : 3 ≤ 2 * j + 1)
    (hp : 73 ≤ P0) (hn : n < A) (hH : A ^ 2 + n ^ 2 = P0 ^ (2 * j + 1))
    (hX : A ≤ q ^ e) (hfac : q ^ e = u.natAbs * J) (hu : u ≠ 0)
    (hsize : u.natAbs ^ 2 ≤ 2 * P0) (hd : (q : ℤ) ∣ u) (hv : ¬ (q : ℤ) ∣ v)
    (hproj : (impar u v j).1 = u * (b * J)) : False := by
  obtain ⟨r, _, hr, _⟩ := expansion_impar u v j
  have hcan := mul_left_cancel₀ hu (hproj.symm.trans hr)
  have hmod : (q : ℤ) ^ 2 ∣ b * J - ((2 * j + 1 : ℕ) : ℤ) * (-v ^ 2) ^ j := by
    push_cast
    rw [hcan, add_sub_cancel_left]
    rw [sq, sq u]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hd hd) r
  have hw : ¬ (q : ℤ) ∣ (-v ^ 2) ^ j := by
    intro h
    have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hsq : (q : ℤ) ∣ v ^ 2 := by simpa using hprime.dvd_of_dvd_pow h
    exact hv (hprime.dvd_of_dvd_pow hsq)
  have hj : J ∣ q ^ e := by rw [hfac]; exact dvd_mul_left J _
  have hjle : J ≤ 2 * j + 1 := by
    rcases cociente_proyeccion q (2 * j + 1) J e _ b hq ht hj hw hmod with h | h <;> omega
  exact exclusion_impar_por_cociente P0 (2 * j + 1) A n (q ^ e) u.natAbs J
    hp ht3 hn hH hX hfac hsize hjle

#print axioms exclusion_desde_proyeccion

end MILO.SectorCompuesto8174
