# Teorema #1603 de MILO — Exclusión Incondicional de Proyecciones Gaussianas No Unitarias de Exponente Primo Impar (`exclusion_desde_proyeccion`)

**Autor:** Guillermo Antonio Rojas Avilés (MILO — Honda, Tolima, Colombia)  
**Sitio web:** https://cuadradosmagicos3x3.com/  
**Identificador en el Índice Maestro de MILO:** `#1603` (`MILO.SectorCompuesto8174.exclusion_desde_proyeccion`)  
**Fuente en el repositorio de investigación:** `FORMAL_N3/ParidadSegundoEjeCompuesto_8_174.lean` (Sección 8.174, líneas 219–241)  
**Verificación formal:** Lean 4.36.0 + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar) y verificación independiente en SymPy 1.14.0 (aritmética exacta).

---

## Español

### 1. Descripción matemática del resultado

En el problema del cuadrado mágico $3\times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales y primitividad), el sector $N_3$ ($\omega(E) = 3$ factores primos $p \equiv 1 \pmod{4}$ en el centro $E$) requiere controlar la descomposición en el anillo de enteros gaussianos $\mathbb{Z}[i]$ de las potencias impares asociadas al segundo eje compuesto.

El **Teorema `#1603`** (`exclusion_desde_proyeccion`) cierra incondicionalmente toda proyección gaussiana no unitaria de exponente primo impar $t = 2j + 1 \ge 3$ sobre una base $P_0 \ge 73$:

> **Teorema `#1603` (`MILO.SectorCompuesto8174.exclusion_desde_proyeccion`).**  
> Sean $q, e, j, P_0, A, n, J \in \mathbb{N}$ y $u, v, b \in \mathbb{Z}$ tales que:
> 1. $q$ y $t = 2j + 1$ son primos, con $t \ge 3$ y $P_0 \ge 73$;
> 2. $n < A$ y $A^2 + n^2 = P_0^{2j+1}$;
> 3. $A \le q^e = |u| \cdot J$, con $u \neq 0$ y $|u|^2 \le 2 P_0$;
> 4. $q \mid u$, $q \nmid v$ y $\operatorname{Re}((u + iv)^{2j+1}) = u \cdot (b J)$.
>
> Entonces el sistema es **inconsistente** (`False`).

### 2. Arquitectura de la demostración y cinco motores estructurales

La demostración combina tres eslabones exactos formalizados en `Teorema1603ExclusionDesdeProyeccion.lean` y cinco motores estructurales complementarios certificados en `Teorema1603ExclusionDesdeProyeccionVerificado.lean`:

1. **Expansión algebraica de segundo orden (`expansion_impar`):** para todo $j \in \mathbb{N}$, existen $r, s \in \mathbb{Z}$ tales que
   $$\operatorname{Re}((u + iv)^{2j+1}) = u \bigl((2j+1)(-v^2)^j + u^2 r\bigr), \qquad \operatorname{Im}((u + iv)^{2j+1}) = v(-v^2)^j + u^2 s.$$
   Al cancelar $u \neq 0$ y usar $q \mid u$, resulta la congruencia exacta de segundo orden $q^2 \mid b J - t(-v^2)^j$.
2. **Rigidez del cociente (`cociente_proyeccion`):** como $J \mid q^e$, $q, t$ son primos y $q \nmid (-v^2)^j$, la congruencia módulo $q^2$ fuerza la dicotomía exacta $J = 1$ o $J = t$ (incluso en el caso ramificado $q = t$), implicando $J \le t$.
3. **Exclusión exponencial (`exclusion_impar_por_cociente`):** encadenando $P_0^t = A^2 + n^2 < 2A^2 \le 2 q^{2e} = 2 |u|^2 J^2 \le 4 P_0 t^2$, se contradice la desigualdad universal $4 t^2 P_0 < P_0^t$ válida para todo $P_0 \ge 7$ y $t \ge 3$.
4. **Motores estructurales (`Teorema1603ExclusionDesdeProyeccionVerificado.lean`):**
   - `desigualdad_exponencial_universal_1603`: umbral óptimo $P_0 \ge 7, t \ge 3$ para $4 t^2 P_0 < P_0^t$ (inversión en $P_0 = 5, t = 3$: $180 > 125$; evaluación en $P_0 = 7$: $252 < 343$; evaluación en $P_0 = 73$: $2\,628 < 389\,017$).
   - `norma_y_expansion_impar_1603`: conservación exacta de norma $(\mathrm{impar}\;u\;v\;j).1^2 + (\mathrm{impar}\;u\;v\;j).2^2 = (u^2+v^2)^{2j+1}$ y formas cerradas para $j = 0, 1, 2$ ($t = 1, 3, 5$).
   - `simetria_signos_y_dicotomia_J_1603`: simetría exacta de signos bajo $u \mapsto -u$ y $v \mapsto -v$, y refinamiento no ramificado ($q \neq t \implies J = 1$).
   - `puente_umbral_cajas_73_1603`: todo primo $p \equiv 1 \pmod{24}$ cumple $p \ge 73$, luego $p^b \ge 73$ para todo $b \ge 1$ y $p^2 \ge 5\,329$.
   - `necesidad_hipotesis_y_testigos_1603`: testigos aritméticos exactos de la frontera $t = 1$ ($169^2 + 120^2 = 42\,961$ primo $< 169\cdot 289$), del umbral $P_0 = 5 < 7$, y del caso ramificado $q = t = 3$ ($J = 3 = t \neq 1$).
   - `teorema_1603_maestro`: síntesis unificada del Teorema `#1603` y sus motores.

### 3. Delimitación honesta del alcance

El Teorema `#1603` cierra incondicionalmente toda proyección gaussiana no unitaria de exponente primo impar $t \ge 3$ en el régimen $P_0 \ge 73$ de la Sección 8.174 dentro de $N_3$. **No** constituye por sí solo el cierre global de $N_3$ ni del problema $9/9$ para centros con $\omega(E) \ge 4$, pues las ramas remanentes de $N_3$ (como el régimen de exponente $t = 1$ y los puentes restantes del segundo eje) se tratan mediante teoremas independientes del Índice Maestro de MILO.

### 4. Contenido del paquete (12 archivos canónicos)

| Archivo | Función |
| :--- | :--- |
| `Articulo_Cientifico_Teorema_1603.pdf` / `.tex` | Artículo científico A4 (márgenes `2.5 cm`, flujo continuo, `0` desbordamientos). |
| `Demostracion_Completa_Teorema_1603.pdf` / `.tex` | Demostración paso a paso autocontenida y correspondencia formal en Lean 4. |
| `Teorema1603ExclusionDesdeProyeccion.lean` | Extracto puro del Teorema `#1603` (`MILO.SectorCompuesto8174.exclusion_desde_proyeccion`). |
| `Teorema1603ExclusionDesdeProyeccionVerificado.lean` | Cinco motores estructurales, `teorema_1603_maestro` y verificación `#print axioms`. |
| `VERIFICACION_FINAL_LEAN.txt` | Certificado formal de compilación en serie, axiomas estándar y SymPy. |
| `verificacion_lean_registro.txt` | Registro íntegro de la salida del compilador Lean 4.36.0 (`-j 1`). |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Configuración reproducible de Lake para Lean `v4.36.0` + Mathlib. |
| `README.md` | Documentación científica bilingüe (Español / English). |

---

## English

### 1. Mathematical Overview

Within the MILO research program on the $3\times 3$ magic square of nine distinct strictly positive integer squares ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, eight equal magic sums, primitive), the three-prime center sector $N_3$ ($\omega(E) = 3$ primes $p \equiv 1 \pmod{4}$) relies on controlling odd prime powers in the Gaussian integer ring $\mathbb{Z}[i]$ along the composite second axis.

**Theorem `#1603`** (`MILO.SectorCompuesto8174.exclusion_desde_proyeccion`) unconditionally eliminates every non-unitary Gaussian projection of odd prime exponent $t = 2j + 1 \ge 3$ over any base $P_0 \ge 73$:

> **Theorem `#1603` (`exclusion_desde_proyeccion`).**  
> Let $q, e, j, P_0, A, n, J \in \mathbb{N}$ and $u, v, b \in \mathbb{Z}$ satisfy:
> 1. $q$ and $t = 2j + 1$ are prime, with $t \ge 3$ and $P_0 \ge 73$;
> 2. $n < A$ and $A^2 + n^2 = P_0^{2j+1}$;
> 3. $A \le q^e = |u| \cdot J$, with $u \neq 0$ and $|u|^2 \le 2 P_0$;
> 4. $q \mid u$, $q \nmid v$, and $\operatorname{Re}((u + iv)^{2j+1}) = u \cdot (b J)$.
>
> Then no such configuration exists (`False`).

### 2. Proof Mechanism and Structural Engines

1. **Second-order Gaussian expansion (`expansion_impar`):** proves $\operatorname{Re}((u+iv)^{2j+1}) = u((2j+1)(-v^2)^j + u^2 r)$, yielding $q^2 \mid b J - t(-v^2)^j$ upon cancelling $u \neq 0$.
2. **Quotient rigidity (`cociente_proyeccion`):** since $J \mid q^e$, $q, t$ are prime, and $q \nmid (-v^2)^j$, the congruence modulo $q^2$ forces $J = 1$ or $J = t$ (even in the ramified case $q = t$), hence $J \le t$.
3. **Exponential contradiction (`exclusion_impar_por_cociente`):** combines $P_0^t = A^2 + n^2 < 2A^2 \le 2|u|^2 J^2 \le 4 P_0 t^2$ with the universal bound $4 t^2 P_0 < P_0^t$ (sharp for all $P_0 \ge 7, t \ge 3$).
4. **Five Verified Structural Engines (`Teorema1603ExclusionDesdeProyeccionVerificado.lean`):** sharp exponential threshold ($P_0 \ge 7$), exact norm preservation for all $j \in \mathbb{N}$, sign symmetries and unramified dichotomy ($q \neq t \implies J = 1$), arithmetic bridge for primes $p \equiv 1 \pmod{24}$ ($p \ge 73$, $p^2 \ge 5\,329$), and constructive necessity witnesses ($t = 1$ prime $42\,961 = 169^2 + 120^2$, $P_0 = 5$, and ramified $q = t = J = 3$).

### 3. Honest Scope Delimitation

Theorem `#1603` unconditionally closes all non-unitary Gaussian projections of odd prime exponent $t \ge 3$ under $P_0 \ge 73$ in Section 8.174 of $N_3$. It does **not** by itself close all of $N_3$ or the general $9/9$ problem for $\omega(E) \ge 4$.

### 4. Formal Verification (Lean 4.36.0 + Mathlib & SymPy 1.14.0)

- **Lean 4.36.0:** serial compilation (`LEAN_NUM_THREADS=1`, `-j 1`), `EXIT_CODE = 0`, `0 sorry`, `0 sorryAx`, no `native_decide`, standard axioms only (`[propext, Classical.choice, Quot.sound]` or `0` axioms).
- **SymPy 1.14.0:** independent exact-arithmetic verification of all identities, thresholds, and witnesses (`ALL_OK`).
