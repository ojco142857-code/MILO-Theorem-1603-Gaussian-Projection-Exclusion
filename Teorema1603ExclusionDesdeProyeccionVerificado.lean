import Teorema1603ExclusionDesdeProyeccion

namespace MILO.Teorema1603Verificado

open MILO.SectorCompuesto8174

/-- **Motor 1:** Desigualdad exponencial universal afilada: `4 * t^2 * P0 < P0^t` vale para
    todo `P0 ≥ 7` y todo `t ≥ 3` (umbral óptimo, pues en `P0 = 5, t = 3` se invierte: `180 > 125`),
    y en el régimen de `#1603` (`P0 ≥ 73, t = 3`) arroja `2628 < 389017`. -/
theorem desigualdad_exponencial_universal_1603 :
    (∀ P0 t : ℕ, 7 ≤ P0 → 3 ≤ t → 4 * t ^ 2 * P0 < P0 ^ t) ∧
    (4 * 3 ^ 2 * 5 > 5 ^ 3 ∧ 4 * 3 ^ 2 * 7 < 7 ^ 3 ∧ 4 * 3 ^ 2 * 73 < 73 ^ 3) := by
  refine ⟨?_, by norm_num⟩
  intro P0 t hp ht
  induction t, ht using Nat.le_induction with
  | base =>
    have h49 : 49 ≤ P0 ^ 2 := by nlinarith
    have hmul : 49 * P0 ≤ P0 ^ 2 * P0 := Nat.mul_le_mul_right P0 h49
    have hpow3 : P0 ^ 2 * P0 = P0 ^ 3 := by ring
    nlinarith
  | succ k hk ih =>
    rw [pow_succ]
    have hstep : 4 * (k + 1) ^ 2 ≤ 4 * k ^ 2 * P0 := by
      nlinarith [Nat.mul_le_mul_left (4 * k ^ 2) hp]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right P0 hstep)
      (Nat.mul_lt_mul_of_pos_right ih (by omega))

/-- **Motor 2:** Conservación exacta de norma en `impar u v j`:
    `(impar u v j).1 ^ 2 + (impar u v j).2 ^ 2 = (u^2 + v^2) ^ (2*j + 1)` para todo `j : ℕ`,
    junto con las formas cerradas explícitas para `j = 0, 1, 2` (`t = 1, 3, 5`). -/
theorem norma_y_expansion_impar_1603 (u v : ℤ) :
    (∀ j : ℕ, (impar u v j).1 ^ 2 + (impar u v j).2 ^ 2 = (u ^ 2 + v ^ 2) ^ (2 * j + 1)) ∧
    ((impar u v 0).1 = u ∧
     (impar u v 1).1 = u * (u ^ 2 - 3 * v ^ 2) ∧
     (impar u v 2).1 = u * (u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4)) := by
  refine ⟨?_, ⟨by simp [impar], by simp [impar]; ring, by simp [impar]; ring⟩⟩
  intro j
  induction j with
  | zero => simp [impar]
  | succ j ih =>
    have hstep : (impar u v (j + 1)).1 ^ 2 + (impar u v (j + 1)).2 ^ 2 =
        ((impar u v j).1 ^ 2 + (impar u v j).2 ^ 2) * (u ^ 2 + v ^ 2) ^ 2 := by
      simp only [impar]; ring
    rw [hstep, ih, ← pow_add]
    congr 1

/-- **Motor 3:** Simetría exacta de signos de `impar` (`u ↦ -u` invierte solo la parte real;
    `v ↦ -v` invierte solo la parte imaginaria) y dicotomía reforzada del cociente:
    cuando `q ≠ t` en `cociente_proyeccion`, necesariamente `J = 1`. -/
theorem simetria_signos_y_dicotomia_J_1603 :
    (∀ u v : ℤ, ∀ j : ℕ,
      (impar (-u) v j).1 = -(impar u v j).1 ∧ (impar (-u) v j).2 = (impar u v j).2) ∧
    (∀ u v : ℤ, ∀ j : ℕ,
      (impar u (-v) j).1 = (impar u v j).1 ∧ (impar u (-v) j).2 = -(impar u v j).2) ∧
    (∀ q t J e : ℕ, ∀ w b : ℤ,
      q.Prime → t.Prime → q ≠ t → J ∣ q ^ e → ¬ (q : ℤ) ∣ w →
      (q : ℤ) ^ 2 ∣ b * J - (t : ℤ) * w → J = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v j
    induction j with
    | zero => simp [impar]
    | succ j ih =>
      simp only [impar, ih.1, ih.2]
      exact ⟨by ring, by ring⟩
  · intro u v j
    induction j with
    | zero => simp [impar]
    | succ j ih =>
      simp only [impar, ih.1, ih.2]
      exact ⟨by ring, by ring⟩
  · intro q t J e w b hq ht hne hj hw hc
    rcases cociente_proyeccion q t J e w b hq ht hj hw hc with h1 | h2
    · exact h1
    · obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp hj
      have hqt : q ∣ t := by
        cases k with
        | zero => simp at h2; exact absurd h2.symm ht.ne_one
        | succ k => rw [← h2]; exact dvd_pow_self q (Nat.succ_ne_zero k)
      exact absurd ((Nat.prime_dvd_prime_iff_eq hq ht).mp hqt) hne

/-- **Motor 4:** Puente aritmético con el umbral `P0 ≥ 73` (`#1602 umbral_cajas`):
    todo primo `p ≡ 1 (mod 24)` satisface `73 ≤ p`, luego `73 ≤ p ^ b` para todo `b ≥ 1`
    y `5329 ≤ p ^ 2`. -/
theorem puente_umbral_cajas_73_1603 (p b : ℕ)
    (hp : p.Prime) (hp24 : p % 24 = 1) (hb : 1 ≤ b) :
    73 ≤ p ∧ 73 ≤ p ^ b ∧ 5329 ≤ p ^ 2 := by
  have h73 : 73 ≤ p := by
    by_contra! h
    have hcases : p = 1 ∨ p = 25 ∨ p = 49 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num at hp
  have hpow : p ≤ p ^ b := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ b := Nat.pow_le_pow_right (by omega) hb
  exact ⟨h73, le_trans h73 hpow, by nlinarith⟩

/-- **Motor 5:** Necesidad constructiva de las hipótesis:
    - Frontera `a = 1` (`t = 1`): `169^2 + (289 - 169)^2 = 42961` es primo `< 169 * 289`,
      y `4 * 1^2 * P0 > P0^1` para todo `P0 > 0`.
    - Umbral `P0 < 7`: en `P0 = 5, t = 3`, `4 * 3^2 * 5 = 180 > 125 = 5^3`.
    - Caso ramificado `q = t = 3` en `cociente_proyeccion`: `(q, t, J, e, w, b) = (3, 3, 3, 1, 1, 1)`
      satisface todas las hipótesis con `J = 3 = t ≠ 1`. -/
theorem necesidad_hipotesis_y_testigos_1603 :
    (Nat.Prime 42961 ∧ 169 ^ 2 + (289 - 169) ^ 2 = 42961 ∧ 42961 < 169 * 289) ∧
    (4 * 3 ^ 2 * 5 > 5 ^ 3) ∧
    (Nat.Prime 3 ∧ 3 ∣ 3 ^ 1 ∧ ¬ (3 : ℤ) ∣ 1 ∧ (3 : ℤ) ^ 2 ∣ 1 * (3 : ℕ) - (3 : ℤ) * 1 ∧ 3 ≠ 1) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num,
          ⟨by norm_num, by norm_num, by omega, by norm_num, by decide⟩⟩

/-- **Teorema Maestro del paquete #1603:** Síntesis unificada del Teorema `#1603`
    (`exclusion_desde_proyeccion`) y sus cinco motores estructurales. -/
theorem teorema_1603_maestro :
    (∀ (q e j P0 A n J : ℕ) (u v b : ℤ),
      q.Prime → (2 * j + 1).Prime → 3 ≤ 2 * j + 1 →
      73 ≤ P0 → n < A → A ^ 2 + n ^ 2 = P0 ^ (2 * j + 1) →
      A ≤ q ^ e → q ^ e = u.natAbs * J → u ≠ 0 →
      u.natAbs ^ 2 ≤ 2 * P0 → (q : ℤ) ∣ u → ¬ (q : ℤ) ∣ v →
      (impar u v j).1 = u * (b * J) → False) ∧
    (∀ P0 t : ℕ, 7 ≤ P0 → 3 ≤ t → 4 * t ^ 2 * P0 < P0 ^ t) ∧
    (∀ u v : ℤ, ∀ j : ℕ, (impar u v j).1 ^ 2 + (impar u v j).2 ^ 2 = (u ^ 2 + v ^ 2) ^ (2 * j + 1)) ∧
    (∀ p b : ℕ, p.Prime → p % 24 = 1 → 1 ≤ b → 73 ≤ p ^ b ∧ 5329 ≤ p ^ 2) := by
  refine ⟨exclusion_desde_proyeccion,
          desigualdad_exponencial_universal_1603.1,
          fun u v j => (norma_y_expansion_impar_1603 u v).1 j,
          fun p b hp hp24 hb => ⟨(puente_umbral_cajas_73_1603 p b hp hp24 hb).2.1,
                                 (puente_umbral_cajas_73_1603 p b hp hp24 hb).2.2⟩⟩

#print axioms exclusion_desde_proyeccion
#print axioms desigualdad_exponencial_universal_1603
#print axioms norma_y_expansion_impar_1603
#print axioms simetria_signos_y_dicotomia_J_1603
#print axioms puente_umbral_cajas_73_1603
#print axioms necesidad_hipotesis_y_testigos_1603
#print axioms teorema_1603_maestro

end MILO.Teorema1603Verificado
