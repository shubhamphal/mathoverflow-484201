module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Elementary Picard Iterates, Liouville's Theorem, and Rational Rigidity

We resolve Question 2 of MathOverflow 484201 and classify elementary Picard iterates across key
autonomous and linear classes via a self-contained proof of Liouville's theorem on constant-
preserving elementary differential towers over complex meromorphic stalks: irreversibility of
non-elementary iterates, realization of every threshold `n ≥ 1`, affine-linear and linear
rational classifications (including two-pole parity and every threshold `n ≥ 3`), and the
autonomous rational logarithmic barrier, sharp thresholds `n = 3, 4, 5`, and generic rigidity.
-/

@[expose] public section

open Complex Filter Polynomial Set Topology
open scoped BigOperators

namespace Mathoverflow484201

/-- Additive map `D : K → K` satisfying the Leibniz rule. -/
def IsFieldDeriv {K : Type*} [CommRing K] (D : K → K) : Prop :=
  (∀ x y : K, D (x + y) = D x + D y) ∧ ∀ x y : K, D (x * y) = D x * y + x * D y

/-- Liouville form `g = D v₀ + ∑ i, c i * (D (v i) / v i)`. -/
def HasLiouvilleForm {K : Type*} [Field K] (D : K → K) (g : K) : Prop :=
  ∃ (v₀ : K) (m : ℕ) (c v : Fin m → K), (∀ i, D (c i) = 0) ∧ (∀ i, v i ≠ 0) ∧
    g = D v₀ + ∑ i : Fin m, c i * (D (v i) / v i)

/-- Subfield `K ≤ Ω` closed under the derivation `D`. -/
def IsDiffSubfield {Ω : Type*} [Field Ω] (D : Ω → Ω) (K : Subfield Ω) : Prop :=
  ∀ x ∈ K, D x ∈ K

/-- Finite constant-preserving tower of algebraic, log, and exp steps. -/
inductive IsElemTower {Ω : Type*} [Field Ω] (D : Ω → Ω) : Subfield Ω → Subfield Ω → Prop
  | refl {K : Subfield Ω} (hK : IsDiffSubfield D K) : IsElemTower D K K
  | step_alg {K L : Subfield Ω} (hK : IsDiffSubfield D K) (θ : Ω)
      (hL : L = Subfield.closure ((K : Set Ω) ∪ {θ})) (hLD : IsDiffSubfield D L)
      (hconst : ∀ x ∈ L, D x = 0 → x ∈ K)
      (halg : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) : IsElemTower D K L
  | step_log {K L : Subfield Ω} (hK : IsDiffSubfield D K) (θ u : Ω)
      (hL : L = Subfield.closure ((K : Set Ω) ∪ {θ})) (hconst : ∀ x ∈ L, D x = 0 → x ∈ K)
      (hu : u ∈ K) (hu0 : u ≠ 0) (hθ : D θ = D u / u) : IsElemTower D K L
  | step_exp {K L : Subfield Ω} (hK : IsDiffSubfield D K) (θ u : Ω)
      (hL : L = Subfield.closure ((K : Set Ω) ∪ {θ})) (hconst : ∀ x ∈ L, D x = 0 → x ∈ K)
      (hu : u ∈ K) (hθ0 : θ ≠ 0) (hθ : D θ / θ = D u) : IsElemTower D K L
  | trans {K M L : Subfield Ω} : IsElemTower D K M → IsElemTower D M L → IsElemTower D K L

section DerivBasics
variable {R : Type*} [CommRing R] {D : R → R}

private lemma IsFieldDeriv.map_zero (hD : IsFieldDeriv D) : D 0 = 0 := by
  simpa using (hD.1 0 0).symm
private lemma IsFieldDeriv.map_one (hD : IsFieldDeriv D) : D 1 = 0 := by
  simpa using (hD.2 1 1).symm
private lemma IsFieldDeriv.map_neg (hD : IsFieldDeriv D) (x : R) : D (-x) = -D x :=
  eq_neg_of_add_eq_zero_left <| by rw [← hD.1, neg_add_cancel, hD.map_zero]
private lemma IsFieldDeriv.map_sub (hD : IsFieldDeriv D) (x y : R) : D (x - y) = D x - D y := by
  simp only [sub_eq_add_neg, hD.1, hD.map_neg]
private lemma IsFieldDeriv.map_natCast (hD : IsFieldDeriv D) : ∀ n : ℕ, D (n : R) = 0
  | 0 => by simp [hD.map_zero]
  | n + 1 => by simp [hD.1, hD.map_natCast n, hD.map_one]
private lemma IsFieldDeriv.map_sum {ι : Type*} (hD : IsFieldDeriv D) (s : Finset ι) (f : ι → R) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) :=
  s.cons_induction (by simp [hD.map_zero]) fun _ _ _ ih => by simp [hD.1, ih]
private lemma IsFieldDeriv.map_pow (hD : IsFieldDeriv D) (x : R) :
    ∀ n : ℕ, D (x ^ n) = (n : R) * x ^ (n - 1) * D x
  | 0 => by simp [hD.map_one]
  | 1 => by simp
  | n + 2 => by
    rw [pow_succ, hD.2, hD.map_pow x (n + 1)]; change _ = ((n + 2 : ℕ) : R) * x ^ (n + 1) * D x
    rw [Nat.add_sub_cancel, pow_succ x n]; push_cast; ring
private lemma IsFieldDeriv.map_const_mul (hD : IsFieldDeriv D) {c : R} (hc : D c = 0) (x : R) :
    D (c * x) = c * D x := by rw [hD.2, hc, zero_mul, zero_add]
private noncomputable def fracDeriv [IsDomain R] (D : R → R) (r : FractionRing R) :
    FractionRing R :=
  let p := (IsLocalization.mk'_surjective (nonZeroDivisors R) r).choose
  let ι := algebraMap R (FractionRing R)
  (ι (D p.1) * ι p.2.1 - ι p.1 * ι (D p.2.1)) / ι p.2.1 ^ 2
private lemma fracDeriv_div [IsDomain R] (hD : IsFieldDeriv D) (A B : R) (hB : B ≠ 0) :
    let ι := algebraMap R (FractionRing R)
    fracDeriv D (ι A / ι B) = (ι (D A) * ι B - ι A * ι (D B)) / ι B ^ 2 := by
  intro ι; have hinj := IsFractionRing.injective R (FractionRing R)
  have hne {x} (hx : x ≠ 0) : ι x ≠ 0 := fun h => hx (hinj (h.trans (map_zero ι).symm))
  let s := IsLocalization.mk'_surjective (nonZeroDivisors R) (ι A / ι B); let p := s.choose
  have h1 := hne (mem_nonZeroDivisors_iff_ne_zero.mp p.2.2); have h2 := hne hB
  have hp : ι p.1 * ι B = ι A * ι p.2.1 :=
    (div_eq_div_iff h1 h2).mp ((IsFractionRing.mk'_eq_div p.2).symm.trans s.choose_spec)
  have hDc : ι (D p.1) * ι B + ι p.1 * ι (D B) = ι (D A) * ι p.2.1 + ι A * ι (D p.2.1) := by
    have h := congrArg (fun x => ι (D x)) (hinj (by simpa only [ι, ← map_mul] using hp))
    rwa [hD.2, hD.2, map_add, map_add, map_mul, map_mul, map_mul, map_mul] at h
  exact (div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)).mpr <| by
    linear_combination ι B * ι p.2.1 * hDc - (ι (D B) * ι p.2.1 + ι B * ι (D p.2.1)) * hp
private lemma fracDeriv_of [IsDomain R] (hD : IsFieldDeriv D) (A : R) : fracDeriv D (algebraMap R
    (FractionRing R) A) = algebraMap R (FractionRing R) (D A) := by
  simpa [hD.map_one] using fracDeriv_div hD A 1 one_ne_zero
private lemma fracDeriv_isFieldDeriv [IsDomain R] (hD : IsFieldDeriv D) : IsFieldDeriv (fracDeriv D)
    := by
  have hne {x} (hx : x ≠ 0) : algebraMap R (FractionRing R) x ≠ 0 :=
    fun h => hx (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero _).symm))
  refine ⟨fun x y => ?_, fun x y => ?_⟩ <;>
    obtain ⟨⟨a, b, hb⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x <;>
    obtain ⟨⟨c, d, hd⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) y <;>
    rw [mem_nonZeroDivisors_iff_ne_zero] at hb hd <;>
    have h1 := hne hb <;> have h2 := hne hd <;> simp only [IsFractionRing.mk'_eq_div] <;>
    [rw [div_add_div _ _ h1 h2, ← map_mul, ← map_mul, ← map_add]; rw [div_mul_div_comm, ← map_mul]]
    <;> rw [← map_mul, fracDeriv_div hD _ _ (mul_ne_zero hb hd), fracDeriv_div hD a b hb,
      fracDeriv_div hD c d hd] <;> simp only [hD.1, hD.2, map_add, map_mul] <;> field_simp <;> ring

end DerivBasics

section FieldDerivBasics
variable {K : Type*} [Field K] {D : K → K}

private lemma IsFieldDeriv.map_inv (hD : IsFieldDeriv D) (x : K) : D x⁻¹ = -D x / x ^ 2 := by
  by_cases hx : x = 0; · simp [hx, hD.map_zero]
  rw [eq_div_iff (pow_ne_zero 2 hx)]
  linear_combination x * ((hD.2 x x⁻¹).symm.trans
    ((congrArg D (mul_inv_cancel₀ hx)).trans hD.map_one)) - D x * inv_mul_cancel₀ hx
private lemma IsFieldDeriv.map_div (hD : IsFieldDeriv D) (x y : K) : D (x / y) = (D x * y - x * D y)
    / y ^ 2 := by
  by_cases hy : y = 0
  · simp [hy, hD.map_zero]
  · rw [div_eq_mul_inv, hD.2, hD.map_inv]; field_simp; ring
private lemma IsFieldDeriv.logDeriv_mul (hD : IsFieldDeriv D) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by rw [hD.2]; field_simp
private lemma IsFieldDeriv.logDeriv_inv (hD : IsFieldDeriv D) (x : K) : D x⁻¹ / x⁻¹ = -(D x / x)
    := by
  by_cases hx : x = 0 <;> [simp [hx]; (rw [hD.map_inv]; field_simp)]
private lemma IsFieldDeriv.map_inv_pow (hD : IsFieldDeriv D) {x : K} (hx : x ≠ 0) :
    ∀ n : ℕ, D (x ^ n)⁻¹ = -(n : K) * D x / x ^ (n + 1)
  | 0 => by simp [hD.map_one]
  | n + 1 => by rw [hD.map_inv, hD.map_pow, Nat.add_sub_cancel]; field_simp; ring
private lemma IsFieldDeriv.restrict {Ω : Type*} [Field Ω] {D : Ω → Ω} (hD : IsFieldDeriv D)
    {K : Subfield Ω} (hK : IsDiffSubfield D K) :
    IsFieldDeriv (fun x : K => (⟨D x.1, hK x.1 x.2⟩ : K)) :=
  ⟨fun x y => Subtype.ext (hD.1 x.1 y.1), fun x y => Subtype.ext (hD.2 x.1 y.1)⟩
private lemma hasLiouvilleForm_of_deriv (D : K → K) (v₀ : K) : HasLiouvilleForm D (D v₀) :=
  ⟨v₀, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
private lemma hasLiouvilleForm_add (hD : IsFieldDeriv D) {g₁ g₂ : K} (h₁ : HasLiouvilleForm D g₁)
    (h₂ : HasLiouvilleForm D g₂) : HasLiouvilleForm D (g₁ + g₂) := by
  rcases h₁ with ⟨v₁, m₁, c₁, u₁, hc₁, hu₁, rfl⟩
  rcases h₂ with ⟨v₂, m₂, c₂, u₂, hc₂, hu₂, rfl⟩
  refine ⟨v₁ + v₂, m₁ + m₂, Fin.append c₁ c₂, Fin.append u₁ u₂,
    Fin.addCases (by simp [hc₁]) (by simp [hc₂]), Fin.addCases (by simp [hu₁]) (by simp [hu₂]), ?_⟩
  simp only [hD.1, Fin.sum_univ_add, Fin.append_left, Fin.append_right]; ring
private lemma isDiffSubfield_closure {Ω : Type*} [Field Ω] {D : Ω → Ω} (hD : IsFieldDeriv D) {s :
    Set Ω} (hs : ∀ y ∈ s, D y ∈ Subfield.closure s) : IsDiffSubfield D (Subfield.closure s) := by
  let L := Subfield.closure s
  let S : Subfield Ω :=
    { carrier := {y | y ∈ L ∧ D y ∈ L}
      mul_mem' := fun {a b} ha hb =>
        ⟨L.mul_mem ha.1 hb.1, hD.2 a b ▸ L.add_mem (L.mul_mem ha.2 hb.1) (L.mul_mem ha.1 hb.2)⟩
      one_mem' := ⟨L.one_mem, hD.map_one.symm ▸ L.zero_mem⟩
      add_mem' := fun {a b} ha hb => ⟨L.add_mem ha.1 hb.1, hD.1 a b ▸ L.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨L.zero_mem, hD.map_zero.symm ▸ L.zero_mem⟩
      neg_mem' := fun {a} ha => ⟨L.neg_mem ha.1, (hD.map_neg a).symm ▸ L.neg_mem ha.2⟩
      inv_mem' := fun {a} ha =>
        ⟨L.inv_mem ha.1, (hD.map_inv a).symm ▸ L.div_mem (L.neg_mem ha.2) (L.pow_mem ha.1 2)⟩ }
  exact fun _ hx => (Subfield.closure_le.mpr (fun y h => ⟨Subfield.subset_closure h, hs y h⟩) :
    L ≤ S) hx |>.2

end FieldDerivBasics

section PolyDeriv
variable {K : Type*} [Field K]

private noncomputable def mapCoeffs (D : K → K) (_hD0 : D 0 = 0) (P : K[X]) : K[X] :=
  P.sum fun n a => Polynomial.monomial n (D a)
private lemma coeff_mapCoeffs {D : K → K} (hD : IsFieldDeriv D) (P : K[X]) (n : ℕ) : (mapCoeffs D
    hD.map_zero P).coeff n = D (P.coeff n) := by
  simp only [mapCoeffs, Polynomial.sum, finsetSum_coeff, coeff_monomial]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n (fun _ _ hb => if_neg hb) (absurd hn), if_pos rfl]
  · rw [Finset.sum_eq_zero fun _ hb => if_neg (fun h : _ = n => hn (h ▸ hb)),
      notMem_support_iff.mp hn, hD.map_zero]
private lemma mapCoeffs_add {D : K → K} (hD : IsFieldDeriv D) (P Q : K[X]) : mapCoeffs D hD.map_zero
    (P + Q) = mapCoeffs D hD.map_zero P + mapCoeffs D hD.map_zero Q := by
  ext n; simp [coeff_mapCoeffs hD, hD.1]
private lemma mapCoeffs_C {D : K → K} (hD : IsFieldDeriv D) (a : K) : mapCoeffs D hD.map_zero (C a)
    = C (D a) := by
  ext; simp only [coeff_mapCoeffs hD, coeff_C]; split_ifs <;> [rfl; exact hD.map_zero]
private lemma mapCoeffs_mul {D : K → K} (hD : IsFieldDeriv D) (P Q : K[X]) : mapCoeffs D hD.map_zero
    (P * Q) = mapCoeffs D hD.map_zero P * Q + P * mapCoeffs D hD.map_zero Q := by
  ext; simp [coeff_mapCoeffs hD, coeff_mul, hD.map_sum, hD.2, Finset.sum_add_distrib]
private lemma natDegree_lt_of_coeffs {P : K[X]} {n : ℕ} (hn : 0 < n) (h : ∀ m, n ≤ m → P.coeff m =
    0) : P.natDegree < n :=
  Nat.lt_of_le_pred hn (natDegree_le_iff_coeff_eq_zero.mpr fun _ hm => h _ (Nat.le_of_pred_lt hm))
private noncomputable def polyDeriv (D : K → K) (hD : IsFieldDeriv D) (dx : K[X]) (P : K[X]) : K[X]
    :=
  mapCoeffs D hD.map_zero P + derivative P * dx
private lemma polyDeriv_isFieldDeriv {D : K → K} (hD : IsFieldDeriv D) (dx : K[X]) : IsFieldDeriv
    (polyDeriv D hD dx) :=
  ⟨fun _ _ => by simp only [polyDeriv, mapCoeffs_add hD, derivative_add]; ring,
   fun _ _ => by simp only [polyDeriv, mapCoeffs_mul hD, derivative_mul]; ring⟩
private lemma polyDeriv_C {D : K → K} (hD : IsFieldDeriv D) (dx : K[X]) (a : K) :
    polyDeriv D hD dx (C a) = C (D a) := by simp [polyDeriv, mapCoeffs_C hD]
private lemma polyDeriv_X {D : K → K} (hD : IsFieldDeriv D) (dx : K[X]) :
    polyDeriv D hD dx X = dx := by
  suffices mapCoeffs D hD.map_zero X = 0 by simp [polyDeriv, this]
  ext; rw [coeff_mapCoeffs hD, coeff_zero, coeff_X]; split_ifs <;> simp [hD.map_one, hD.map_zero]
private lemma eval₂_polyDeriv {L : Type*} [Field L] {DK : K → K} {DL : L → L} (hDK : IsFieldDeriv
    DK) (hDL : IsFieldDeriv DL) (ι : K →+* L) (hcomm : ∀ a : K, DL (ι a) = ι (DK a)) (θ : L) (P :
    K[X]) : DL (eval₂ ι θ P) = eval₂ ι θ (mapCoeffs DK hDK.map_zero P) + eval₂ ι θ (derivative P) *
    DL θ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, hDL.1, hp, hq, mapCoeffs_add hDK, derivative_add]; ring
  | monomial n a =>
    have hmc : mapCoeffs DK hDK.map_zero (monomial n a) = monomial n (DK a) := by
      ext m; simp only [coeff_mapCoeffs hDK, coeff_monomial]
      split_ifs <;> [rfl; exact hDK.map_zero]
    simp only [eval₂_monomial, hDL.2, hcomm, hDL.map_pow, derivative_monomial, hmc, map_mul,
      map_natCast]; ring

end PolyDeriv

section TranscendentalStep
variable {K : Type*} [Field K]

private noncomputable abbrev frMap : K[X] →+* FractionRing K[X] :=
  algebraMap K[X] (FractionRing K[X])
private lemma frMap_inj : Function.Injective (frMap (K := K)) :=
  IsFractionRing.injective K[X] (FractionRing K[X])
private lemma frMap_ne {P : K[X]} (hP : P ≠ 0) : frMap P ≠ 0 :=
  fun h => hP (frMap_inj (h.trans (map_zero _).symm))
private lemma frMap_ne_of_ndvd {P B : K[X]} (h : ¬ P ∣ B) : frMap B ≠ 0 :=
  frMap_ne fun h0 => h (h0 ▸ dvd_zero P)
private lemma fr_div_rep (r : FractionRing K[X]) : ∃ A B : K[X], B ≠ 0 ∧ r = frMap A / frMap B := by
  obtain ⟨⟨A, B⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors K[X]) r
  exact ⟨A, B.1, mem_nonZeroDivisors_iff_ne_zero.mp B.2, by dsimp; rw [IsFractionRing.mk'_eq_div]⟩
private noncomputable def ratFuncDeriv (DK : K → K) (hDK : IsFieldDeriv DK) (dx : K[X]) (r :
    FractionRing K[X]) : FractionRing K[X] :=
  let pair := (IsLocalization.mk'_surjective (nonZeroDivisors K[X]) r).choose
  let Dp := polyDeriv DK hDK dx
  (algebraMap K[X] (FractionRing K[X]) (Dp pair.1) *
      algebraMap K[X] (FractionRing K[X]) pair.2.1 -
    algebraMap K[X] (FractionRing K[X]) pair.1 *
      algebraMap K[X] (FractionRing K[X]) (Dp pair.2.1)) /
    (algebraMap K[X] (FractionRing K[X]) pair.2.1) ^ 2
private lemma ratFuncDeriv_of_poly {DK : K → K} (hDK : IsFieldDeriv DK) (dx : K[X]) (P : K[X]) :
    ratFuncDeriv DK hDK dx (algebraMap K[X] (FractionRing K[X]) P) = algebraMap K[X] (FractionRing
    K[X]) (polyDeriv DK hDK dx P) :=
  fracDeriv_of (polyDeriv_isFieldDeriv hDK dx) P
private lemma ratFuncDeriv_div {DK : K → K} (hDK : IsFieldDeriv DK) (dx A B : K[X]) (hB : B ≠ 0) :
    ratFuncDeriv DK hDK dx (frMap A / frMap B) = (frMap (polyDeriv DK hDK dx A) * frMap B - frMap A
    * frMap (polyDeriv DK hDK dx B)) / frMap B ^ 2 :=
  fracDeriv_div (polyDeriv_isFieldDeriv hDK dx) A B hB
private lemma ratFuncDeriv_isFieldDeriv {DK : K → K} (hDK : IsFieldDeriv DK) (dx : K[X]) :
    IsFieldDeriv (ratFuncDeriv DK hDK dx) :=
  fracDeriv_isFieldDeriv (polyDeriv_isFieldDeriv hDK dx)
private def IsLocalAt (P : K[X]) (r : FractionRing K[X]) : Prop :=
  ∃ A B : K[X], ¬ (P ∣ B) ∧
    r = algebraMap K[X] (FractionRing K[X]) A / algebraMap K[X] (FractionRing K[X]) B
private lemma isLocalAt_add {P : K[X]} (hP : Irreducible P) {r₁ r₂ : FractionRing K[X]} (h₁ :
    IsLocalAt P r₁) (h₂ : IsLocalAt P r₂) : IsLocalAt P (r₁ + r₂) := by
  rcases h₁ with ⟨A₁, B₁, hB₁, rfl⟩; rcases h₂ with ⟨A₂, B₂, hB₂, rfl⟩
  exact ⟨A₁ * B₂ + B₁ * A₂, B₁ * B₂, fun h => (hP.prime.dvd_or_dvd h).elim hB₁ hB₂, by
    simp [div_add_div _ _ (frMap_ne_of_ndvd hB₁) (frMap_ne_of_ndvd hB₂)]⟩
private lemma isLocalAt_sub {P : K[X]} (hP : Irreducible P) {r₁ r₂ : FractionRing K[X]} (h₁ :
    IsLocalAt P r₁) (h₂ : IsLocalAt P r₂) : IsLocalAt P (r₁ - r₂) :=
  let ⟨A, B, hB, e⟩ := h₂; isLocalAt_add hP h₁ ⟨-A, B, hB, by simp [e, neg_div]⟩
private lemma isLocalAt_mul {P : K[X]} (hP : Irreducible P) {r₁ r₂ : FractionRing K[X]} (h₁ :
    IsLocalAt P r₁) (h₂ : IsLocalAt P r₂) : IsLocalAt P (r₁ * r₂) := by
  rcases h₁ with ⟨A₁, B₁, hB₁, rfl⟩; rcases h₂ with ⟨A₂, B₂, hB₂, rfl⟩
  exact ⟨A₁ * A₂, B₁ * B₂, fun h => (hP.prime.dvd_or_dvd h).elim hB₁ hB₂,
    by simp [div_mul_div_comm]⟩
private lemma isLocalAt_poly {P : K[X]} (hP : Irreducible P) (A : K[X]) : IsLocalAt P (algebraMap
    K[X] (FractionRing K[X]) A) :=
  ⟨A, 1, hP.not_isUnit ∘ isUnit_of_dvd_one, by simp⟩
private lemma isLocalAt_deriv {DK : K → K} (hDK : IsFieldDeriv DK) {dx P : K[X]} (hP : Irreducible
    P) {r : FractionRing K[X]} (hr : IsLocalAt P r) : IsLocalAt P (ratFuncDeriv DK hDK dx r) := by
  rcases hr with ⟨A, B, hB, rfl⟩
  exact ⟨polyDeriv DK hDK dx A * B - A * polyDeriv DK hDK dx B, B ^ 2, hB ∘ hP.prime.dvd_of_dvd_pow,
    by simp [ratFuncDeriv_div hDK dx A B fun h => hB (h ▸ dvd_zero P)]⟩
private lemma isLocalAt_sum {ι : Type*} {P : K[X]} (hP : Irreducible P) (s : Finset ι) (f : ι →
    FractionRing K[X]) (hf : ∀ i ∈ s, IsLocalAt P (f i)) : IsLocalAt P (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using isLocalAt_poly hP 0
  | cons a s h ih =>
    rw [Finset.sum_cons h]; exact isLocalAt_add hP (hf a (s.mem_cons_self a))
      (ih fun _ m => hf _ (Finset.mem_cons_of_mem m))
private lemma factor_out_irred {P : K[X]} (hP : Irreducible P) {A : K[X]} (hA : A ≠ 0) : ∃ (k : ℕ)
    (A₀ : K[X]), A = P ^ k * A₀ ∧ ¬ P ∣ A₀ := by
  induction hn : A.natDegree using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hd : P ∣ A
    · obtain ⟨Q, rfl⟩ := hd; have hQ := right_ne_zero_of_mul hA
      obtain ⟨k, A₀, rfl, hnd⟩ := ih Q.natDegree
        (by have := hP.natDegree_pos; rw [← hn, natDegree_mul hP.ne_zero hQ]; omega) hQ rfl
      exact ⟨k + 1, A₀, by rw [pow_succ', mul_assoc], hnd⟩
    · exact ⟨0, A, (one_mul A).symm, hd⟩
private lemma isLocalAt_of_pole_ode [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) {dx P : K[X]}
    (hP : Irreducible P) (hnd : ¬ P ∣ polyDeriv DK hDK dx P) {U A : FractionRing K[X]}
    (hA : IsLocalAt P A) (hB : IsLocalAt P (frMap P * (ratFuncDeriv DK hDK dx U + A * U))) :
    IsLocalAt P U := by
  by_contra hn; have hD := ratFuncDeriv_isFieldDeriv hDK dx; have hιP := frMap_ne hP.ne_zero
  obtain ⟨N₀, D₀, hD₀, rfl⟩ := fr_div_rep U
  obtain ⟨a, M, rfl, hM⟩ := factor_out_irred hP fun h : N₀ = 0 =>
    hn (by simpa [h] using isLocalAt_poly hP 0)
  obtain ⟨b, N, rfl, hN⟩ := factor_out_irred hP hD₀
  have : a < b := not_le.mp fun h => hn ⟨P ^ (a - b) * M, N, hN, by
    rw [show P ^ a = P ^ (a - b) * P ^ b by rw [← pow_add, Nat.sub_add_cancel h]]
    simp only [map_mul, map_pow]; field_simp [frMap_ne_of_ndvd hN]⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = a + (j + 1) := ⟨b - a - 1, by omega⟩
  set q := frMap M / frMap N; have hqL : IsLocalAt P q := ⟨M, N, hN, rfl⟩
  obtain ⟨R, S, hS, hRS⟩ := isLocalAt_sub hP (isLocalAt_mul hP (isLocalAt_poly hP (P ^ j)) hB)
    (isLocalAt_add hP (isLocalAt_deriv hDK hP hqL) (isLocalAt_mul hP hA hqL))
  have heq : frMap (C (-((j + 1 : ℕ) : K)) * polyDeriv DK hDK dx P) * q =
      frMap P * (frMap R / frMap S) := by
    rw [← hRS, map_pow, show frMap (P ^ a * M) / frMap (P ^ (a + (j + 1)) * N) =
        (frMap P ^ (j + 1))⁻¹ * q by
      simp only [map_mul, map_pow, pow_add, q]; field_simp [frMap_ne_of_ndvd hN], hD.2,
      hD.map_inv_pow hιP, ratFuncDeriv_of_poly]; field_simp
    simp only [map_mul, map_neg, map_natCast]; ring
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (frMap_ne_of_ndvd hN) (frMap_ne_of_ndvd hS),
    ← map_mul, ← map_mul, ← map_mul, ← map_mul] at heq
  have hk : -((j + 1 : ℕ) : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr j.succ_ne_zero)
  exact (((hP.prime.dvd_or_dvd ⟨R * N, by linear_combination frMap_inj heq⟩).resolve_right hS
    |> hP.prime.dvd_or_dvd).resolve_right hM |> hP.prime.dvd_or_dvd).elim
    (fun c => hP.not_isUnit (isUnit_of_dvd_unit c (isUnit_C.mpr hk.isUnit))) hnd
private lemma isLocalAt_of_linear_ode [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) {dx P :
    K[X]} (hP : Irreducible P) (hndvd : ¬ (P ∣ polyDeriv DK hDK dx P)) {U A B : FractionRing K[X]}
    (hA : IsLocalAt P A) (hB : IsLocalAt P B) (hode : ratFuncDeriv DK hDK dx U + A * U = B) :
    IsLocalAt P U :=
  isLocalAt_of_pole_ode hDK hP hndvd hA (hode.symm ▸ isLocalAt_mul hP (isLocalAt_poly hP P) hB)
private lemma exists_monic_irred_mul {D : K[X]} (h : 0 < D.natDegree) : ∃ P Q : K[X], P.Monic ∧
    Irreducible P ∧ D = P * Q := by
  obtain ⟨R, hi, Q, rfl⟩ := exists_irreducible_of_natDegree_pos h
  have hc := leadingCoeff_ne_zero.mpr hi.ne_zero
  exact ⟨C R.leadingCoeff⁻¹ * R, C R.leadingCoeff * Q,
    by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc],
    Associated.irreducible ⟨Units.map C.toMonoidHom (.mk0 _ (inv_ne_zero hc)), by simp [mul_comm]⟩
      hi, by rw [mul_mul_mul_comm, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]⟩
private lemma poly_of_forall_isLocalAt {r : FractionRing K[X]} (hr : ∀ P : K[X], P.Monic →
    Irreducible P → IsLocalAt P r) : ∃ Q : K[X], r = algebraMap K[X] (FractionRing K[X]) Q := by
  obtain ⟨A, D, hD0, rfl⟩ := fr_div_rep r
  induction hn : D.natDegree using Nat.strong_induction_on generalizing A D with | h n ih => ?_
  rcases Nat.eq_zero_or_pos D.natDegree with h0 | hpos
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp h0
    exact ⟨C a⁻¹ * A, by rw [map_mul, div_eq_iff (frMap_ne hD0), mul_right_comm, ← map_mul, ← C_mul,
      inv_mul_cancel₀ (C_ne_zero.mp hD0), C_1, map_one, one_mul]⟩
  · obtain ⟨P, D₁, hPm, hPi, rfl⟩ := exists_monic_irred_mul hpos
    obtain ⟨A₁, B₁, hB₁, heq⟩ := hr P hPm hPi
    rw [div_eq_div_iff (frMap_ne hD0) (frMap_ne_of_ndvd hB₁), ← map_mul, ← map_mul] at heq
    obtain ⟨A₂, rfl⟩ : P ∣ A :=
      (hPi.prime.dvd_or_dvd ⟨A₁ * D₁, by linear_combination frMap_inj heq⟩).resolve_right hB₁
    have hD₁ := right_ne_zero_of_mul hD0
    have hc : frMap (P * A₂) / frMap (P * D₁) = frMap A₂ / frMap D₁ := by
      simp [mul_div_mul_left _ _ (frMap_ne hPi.ne_zero)]
    exact hc ▸ ih D₁.natDegree (by have := hPi.natDegree_pos; rw [← hn,
      natDegree_mul hPi.ne_zero hD₁]; omega) A₂ D₁ hD₁ (fun R hm hi => hc ▸ hr R hm hi) rfl
private lemma laurent_of_forall_ne_X_isLocalAt {r : FractionRing K[X]} (hr : ∀ P : K[X], P.Monic →
    Irreducible P → P ≠ X → IsLocalAt P r) : ∃ (Q : K[X]) (N : ℕ), r = frMap Q / frMap X ^ N := by
  classical
  obtain ⟨A, B, hB0, rfl⟩ := fr_div_rep r
  obtain ⟨N, D, rfl, hXD⟩ := factor_out_irred irreducible_X hB0
  obtain ⟨Q, hQ⟩ := poly_of_forall_isLocalAt (r := frMap A / frMap D) fun P hm hi =>
    if hPX : P = X then ⟨A, D, hPX ▸ hXD, rfl⟩ else
      let ⟨A₁, B₁, hB₁, e⟩ := hr P hm hi hPX; ⟨X ^ N * A₁, B₁, hB₁, by
        rw [map_mul, map_pow, ← div_div, div_right_comm,
          div_eq_iff (pow_ne_zero N (frMap_ne (K := K) X_ne_zero))] at e
        rw [e, map_mul, map_pow]; ring⟩
  exact ⟨Q, N, by rw [map_mul, map_pow, ← div_div, div_right_comm, hQ]⟩
private lemma ndvd_of_monic_irred_ne {P Q : K[X]} (hPm : P.Monic) (hPi : Irreducible P) (hQm :
    Q.Monic) (hQi : Irreducible Q) (hne : Q ≠ P) : ¬ P ∣ Q :=
  fun h => hne (eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi h)).symm
private lemma eq_zero_of_isLocalAt_div {P Q : K[X]} (hPi : Irreducible P) (hnd : ¬ P ∣ Q) {c : K} (h
    : IsLocalAt P (frMap (C c * Q) / frMap P)) : c = 0 := by
  by_contra hc; obtain ⟨A, B, hB, heq⟩ := h
  rw [div_eq_div_iff (frMap_ne hPi.ne_zero) (frMap_ne_of_ndvd hB), ← map_mul, ← map_mul] at heq
  exact ((hPi.prime.dvd_or_dvd ⟨A, by linear_combination frMap_inj heq⟩).resolve_right hB
    |> hPi.prime.dvd_or_dvd).elim
    (fun h => hPi.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr (Ne.isUnit hc)))) hnd
private lemma liouville_ratFunc_decomp [CharZero K] [DecidableEq K[X]] {DK : K → K}
    (hDK : IsFieldDeriv DK) {dx : K[X]}
    (hconst : ∀ r, ratFuncDeriv DK hDK dx r = 0 → ∃ c, r = frMap (C c)) {g : FractionRing K[X]}
    (hg : HasLiouvilleForm (ratFuncDeriv DK hDK dx) g) :
    let ld (P : K[X]) := frMap (polyDeriv DK hDK dx P) / frMap P
    ∃ (v₀ : FractionRing K[X]) (m : ℕ) (c u : Fin m → K) (S : Finset K[X]) (γ : K[X] → K),
      (∀ i, DK (c i) = 0) ∧ (∀ i, u i ≠ 0) ∧ (∀ P ∈ S, P.Monic ∧ Irreducible P ∧ DK (γ P) = 0) ∧
      g = ratFuncDeriv DK hDK dx v₀ + frMap (C (∑ i, c i * (DK (u i) / u i))) +
        ∑ P ∈ S, frMap (C (γ P)) * ld P ∧
      (∀ P, P.Monic → Irreducible P → IsLocalAt P (frMap (C (∑ i, c i * (DK (u i) / u i))) +
        ∑ R ∈ S.erase P, frMap (C (γ R)) * ld R)) ∧
      ∀ P, P.Monic → Irreducible P → ¬ P ∣ polyDeriv DK hDK dx P → IsLocalAt P g →
        IsLocalAt P v₀ ∧ (P ∈ S → γ P = 0) := by
  intro ld; let D := ratFuncDeriv DK hDK dx; have hD := ratFuncDeriv_isFieldDeriv hDK dx
  open Finset in
  have hpoly (A : K[X]) (hA : A ≠ 0) : ∃ (T : Finset K[X]) (e : K[X] → ℕ),
      (∀ P ∈ T, P.Monic ∧ Irreducible P) ∧ (∀ P ∉ T, e P = 0) ∧
      D (frMap A) / frMap A = frMap (C (DK A.leadingCoeff / A.leadingCoeff)) +
        ∑ P ∈ T, (e P : FractionRing K[X]) * ld P := by
    induction hn : A.natDegree using Nat.strong_induction_on generalizing A with | h n ih => ?_
    rcases Nat.eq_zero_or_pos A.natDegree with h0 | hpos
    · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp h0
      exact ⟨∅, 0, by simp, by simp, by simp [D, ratFuncDeriv_of_poly, polyDeriv_C,
        div_eq_iff (frMap_ne hA), ← map_mul, div_mul_cancel₀ _ (C_ne_zero.mp hA)]⟩
    · obtain ⟨P, Q, hPm, hPi, rfl⟩ := exists_monic_irred_mul hpos
      have hQ := right_ne_zero_of_mul hA
      obtain ⟨T, e, hT, he0, hQe⟩ := ih Q.natDegree
        (by have := hPi.natDegree_pos; rw [← hn, natDegree_mul hPi.ne_zero hQ]; omega) Q hQ rfl
      refine ⟨insert P T, fun R => e R + if R = P then 1 else 0,
        fun R hR => (Finset.mem_insert.mp hR).elim (· ▸ ⟨hPm, hPi⟩) (hT R),
        fun R hR => by simp_all [Finset.mem_insert], ?_⟩
      rw [map_mul, hD.logDeriv_mul (frMap_ne hPi.ne_zero) (frMap_ne hQ), hQe, leadingCoeff_mul,
        hPm.leadingCoeff, one_mul, show D (frMap P) / frMap P = ld P by
          dsimp only [D, ld]; rw [ratFuncDeriv_of_poly]]
      simp only [Nat.cast_add, add_mul, sum_add_distrib, apply_ite Nat.cast, Nat.cast_one,
        Nat.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_insert_self, ↓reduceIte]
      rw [← sum_subset (Finset.subset_insert P T) fun R _ h => by simp [he0 R h]]; ring
  rcases hg with ⟨v₀, m, cL, v, hcL, hv, hgeq⟩
  choose c hc using fun i => hconst (cL i) (hcL i)
  have hc0 (i) : DK (c i) = 0 := C_eq_zero.mp <| frMap_inj <| by
    simpa [hc i, ratFuncDeriv_of_poly, polyDeriv_C] using hcL i
  have hrat (r) (hr : r ≠ 0) : ∃ (u : K) (T : Finset K[X]) (e : K[X] → K), u ≠ 0 ∧
      (∀ P ∈ T, P.Monic ∧ Irreducible P) ∧ (∀ P ∉ T, e P = 0) ∧ (∀ P, DK (e P) = 0) ∧
      D r / r = frMap (C (DK u / u)) + ∑ P ∈ T, frMap (C (e P)) * ld P := by
    obtain ⟨A, B, hB, rfl⟩ := fr_div_rep r; have hA : A ≠ 0 := fun h => hr (by simp [h])
    obtain ⟨TA, eA, hTA, hA0, hAe⟩ := hpoly A hA; obtain ⟨TB, eB, hTB, hB0, hBe⟩ := hpoly B hB
    have hAl := leadingCoeff_ne_zero.mpr hA; have hBl := leadingCoeff_ne_zero.mpr hB
    refine ⟨A.leadingCoeff * B.leadingCoeff⁻¹, TA ∪ TB, fun P => eA P - eB P,
      mul_ne_zero hAl (inv_ne_zero hBl),
      fun P h => (Finset.mem_union.mp h).elim (hTA P) (hTB P),
      fun P h => by simp [Finset.notMem_union.mp h, hA0, hB0],
      fun _ => by simp [hDK.map_sub, hDK.map_natCast], ?_⟩
    rw [div_eq_mul_inv (frMap A), hD.logDeriv_mul (frMap_ne hA) (inv_ne_zero (frMap_ne hB)),
      hD.logDeriv_inv, hAe, hBe, hDK.logDeriv_mul hAl (inv_ne_zero hBl), hDK.logDeriv_inv,
      sum_subset (s₂ := TA ∪ TB) Finset.subset_union_left fun P _ h => by simp [hA0 P h],
      sum_subset (s₂ := TA ∪ TB) Finset.subset_union_right fun P _ h => by simp [hB0 P h]]
    simp only [map_add, map_neg, map_sub, map_natCast, sub_mul, sum_sub_distrib]; ring
  choose u T e hu hT he0 heD heq using fun i => hrat (v i) (hv i)
  let S := Finset.univ.biUnion T; let γ (P) := ∑ i, c i * e i P
  have hS (P) (hP : P ∈ S) : P.Monic ∧ Irreducible P ∧ DK (γ P) = 0 := by
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hP
    exact ⟨(hT i P hi).1, (hT i P hi).2, (hDK.map_sum _ _).trans <|
      sum_eq_zero fun j _ => by simp [hDK.2, hc0 j, heD j P]⟩
  have hge : g = D v₀ + frMap (C (∑ i, c i * (DK (u i) / u i))) +
      ∑ P ∈ S, frMap (C (γ P)) * ld P := by
    have hsub (i) := sum_subset (subset_biUnion_of_mem T (Finset.mem_univ i))
      fun P _ h => by simp [he0 i P h] (f := fun P => frMap (C (e i P)) * ld P)
    simp only [hgeq, hc, show ∀ i, ratFuncDeriv DK hDK dx (v i) = D (v i) from fun _ => rfl, heq,
      hsub, mul_add, sum_add_distrib, map_sum, map_mul, mul_sum, ← mul_assoc, ← add_assoc]
    congr 1; rw [sum_comm]
    exact sum_congr rfl fun _ _ => by simp only [γ, map_sum, map_mul, sum_mul]
  let g₀ := ∑ i, c i * (DK (u i) / u i)
  have her (P) (hPm : P.Monic) (hPi : Irreducible P) :
      IsLocalAt P (frMap (C g₀) + ∑ R ∈ S.erase P, frMap (C (γ R)) * ld R) :=
    isLocalAt_add hPi (isLocalAt_poly hPi _) (isLocalAt_sum hPi _ _ fun R hR =>
      let ⟨hm, hi, _⟩ := hS R (mem_of_mem_erase hR)
      ⟨C (γ R) * polyDeriv DK hDK dx R, R, ndvd_of_monic_irred_ne hPm hPi hm hi
        (ne_of_mem_erase hR), by simp [ld, mul_div_assoc]⟩)
  refine ⟨v₀, m, c, u, S, γ, hc0, hu, hS, hge, her, fun P hPm hPi hnd hgl => ?_⟩
  have hv₀ := isLocalAt_of_pole_ode hDK hPi hnd (by simpa using isLocalAt_poly hPi 0) <| by
    have hPs : IsLocalAt P (frMap P * (frMap (C g₀) + ∑ R ∈ S, frMap (C (γ R)) * ld R)) :=
      if hP : P ∈ S then by
        rw [← add_sum_erase S _ hP, add_left_comm, mul_add, show frMap P * (_ * ld P) =
          frMap (C (γ P) * polyDeriv DK hDK dx P) by
            rw [map_mul, mul_left_comm, mul_div_cancel₀ _ (frMap_ne hPi.ne_zero)]]
        exact isLocalAt_add hPi (isLocalAt_poly hPi _)
          (isLocalAt_mul hPi (isLocalAt_poly hPi P) (her P hPm hPi))
      else by simpa [erase_eq_of_notMem hP] using
        isLocalAt_mul hPi (isLocalAt_poly hPi P) (her P hPm hPi)
    convert isLocalAt_sub hPi (isLocalAt_mul hPi (isLocalAt_poly hPi P) hgl) hPs using 1
    rw [zero_mul, add_zero]; linear_combination -frMap P * hge
  refine ⟨hv₀, fun hP => eq_zero_of_isLocalAt_div hPi hnd ?_⟩
  convert isLocalAt_sub hPi (isLocalAt_sub hPi hgl (isLocalAt_deriv hDK hPi hv₀)) (her P hPm hPi)
    using 1
  rw [← add_sum_erase S _ hP] at hge; rw [map_mul, mul_div_assoc]; linear_combination -hge
private lemma natDegree_log_polyDeriv_lt {DK : K → K} (hDK : IsFieldDeriv DK) (d : K) {P : K[X]}
    (hPm : P.Monic) (hpos : 0 < P.natDegree) : (polyDeriv DK hDK (C d) P).natDegree < P.natDegree :=
  (natDegree_add_le _ _).trans_lt <| max_lt (natDegree_lt_of_coeffs hpos fun m hm =>
    (coeff_mapCoeffs hDK P m).trans <| (eq_or_lt_of_le hm).elim
      (fun e => by rw [← e, hPm.coeff_natDegree, hDK.map_one])
      fun h => by rw [coeff_eq_zero_of_natDegree_lt h, hDK.map_zero]) <|
    (natDegree_mul_C_le _ d).trans_lt (natDegree_derivative_lt hpos.ne')
private lemma log_step_not_dvd_polyDeriv {DK : K → K} (hDK : IsFieldDeriv DK) (d : K)
    (hconst : ∀ r : FractionRing K[X], ratFuncDeriv DK hDK (C d) r = 0 →
      ∃ c : K, r = algebraMap K[X] (FractionRing K[X]) (C c))
    {P : K[X]} (hPmon : P.Monic) (hPirr : Irreducible P) :
    ¬ (P ∣ polyDeriv DK hDK (C d) P) := fun hd =>
  let ⟨_, hc⟩ := hconst (frMap P) (by simp [ratFuncDeriv_of_poly, Classical.byContradiction fun h =>
    (natDegree_log_polyDeriv_lt hDK d hPmon hPirr.natDegree_pos).not_ge (natDegree_le_of_dvd hd h)])
  hPirr.natDegree_pos.ne' (by rw [frMap_inj hc, natDegree_C])
private lemma log_trans_poly_liouville [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) (d : K)
    (hconst : ∀ r : FractionRing K[X], ratFuncDeriv DK hDK (C d) r = 0 → ∃ c : K, r = algebraMap
    K[X] (FractionRing K[X]) (C c)) {G : K[X]} (hG : HasLiouvilleForm (ratFuncDeriv DK hDK (C d))
    (algebraMap K[X] (FractionRing K[X]) G)) : ∃ (Q : K[X]) (m : ℕ) (c u : Fin m → K), (∀ i, DK (c
    i) = 0) ∧ (∀ i, u i ≠ 0) ∧ G = polyDeriv DK hDK (C d) Q + C (∑ i : Fin m, c i * (DK (u i) / u
    i)) := by
  classical
  obtain ⟨v₀, m, c, u, S, γ, hc, hu, hS, hge, -, hloc⟩ := liouville_ratFunc_decomp hDK hconst hG
  have hl (P) (hm : P.Monic) (hi : Irreducible P) :=
    hloc P hm hi (log_step_not_dvd_polyDeriv hDK d hconst hm hi) (isLocalAt_poly hi G)
  obtain ⟨Q, rfl⟩ := poly_of_forall_isLocalAt fun P hm hi => (hl P hm hi).1
  rw [Finset.sum_eq_zero (s := S) fun P hP => by simp [(hl P (hS P hP).1 (hS P hP).2.1).2 hP],
    add_zero, ratFuncDeriv_of_poly, ← map_add] at hge
  exact ⟨Q, m, c, u, hc, hu, frMap_inj hge⟩
private lemma log_trans_linear_pole_relations [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) (d b
    : K) (hconst : ∀ r : FractionRing K[X], ratFuncDeriv DK hDK (C d) r = 0 → ∃ c : K, r =
    algebraMap K[X] (FractionRing K[X]) (C c)) {M : ℕ} (hM : 1 ≤ M) (a : ℕ → K) {greg : FractionRing
    K[X]} (hgreg : IsLocalAt (X + C b) greg) (hg : HasLiouvilleForm (ratFuncDeriv DK hDK (C d)) ((∑
    j ∈ Finset.Icc 1 M, algebraMap K[X] (FractionRing K[X]) (C (a j)) / (algebraMap K[X]
    (FractionRing K[X]) (X + C b)) ^ j) + greg)) : ∃ (γ : K) (u : ℕ → K), DK γ = 0 ∧ u 0 = 0 ∧ u M =
    0 ∧ a 1 = DK (u 1) + γ * (d + DK b) ∧ ∀ j ∈ Finset.Icc 1 (M - 1), a (j + 1) = DK (u (j + 1)) -
    (j : K) * (d + DK b) * u j := by
  classical
  open Finset in
  have hD := ratFuncDeriv_isFieldDeriv hDK (C d); let P : K[X] := X + C b
  have hPm := monic_X_add_C b
  have hPi : Irreducible P := irreducible_of_degree_eq_one (degree_X_add_C b)
  have hnd := log_step_not_dvd_polyDeriv hDK d hconst hPm hPi; have hιP := frMap_ne hPi.ne_zero
  have hDP : polyDeriv DK hDK (C d) P = C (d + DK b) := by
    simp [P, (polyDeriv_isFieldDeriv hDK (C d)).1, polyDeriv_X, polyDeriv_C, C_add]
  have hπ0 : d + DK b ≠ 0 := fun h => hnd (by rw [hDP, h, C_0]; exact dvd_zero P)
  induction M, hM using Nat.le_induction generalizing a with
  | base =>
    simp only [Finset.Icc_self, sum_singleton, pow_one, Nat.sub_self,
      Finset.Icc_eq_empty_of_lt one_pos] at hg ⊢
    obtain ⟨v₀, _, c, uL, S, γf, -, -, hS, hge, her, -⟩ := liouville_ratFunc_decomp hDK hconst hg
    let γ := if P ∈ S then γf P else 0; let r₀ := frMap (C (∑ i, c i * (DK (uL i) / uL i))) +
      ∑ R ∈ S.erase P, frMap (C (γf R)) * (frMap (polyDeriv DK hDK (C d) R) / frMap R)
    have hreg : IsLocalAt P (greg - r₀) := isLocalAt_sub hPi hgreg (her P hPm hPi)
    have hDv : ratFuncDeriv DK hDK (C d) v₀ =
        frMap (C (a 1 - γ * (d + DK b))) / frMap P + (greg - r₀) := by
      change frMap (C (a 1)) / frMap P + greg = _ at hge; dsimp only [r₀] at hge ⊢
      rw [C_sub, map_sub, sub_div]
      by_cases hPS : P ∈ S
      · rw [← add_sum_erase S _ hPS, hDP, ← mul_div_assoc, ← map_mul, ← C_mul] at hge
        simp only [γ, if_pos hPS]; linear_combination -hge
      · simp only [erase_eq_of_notMem hPS, γ, if_neg hPS, zero_mul, map_zero, zero_div]
        linear_combination -hge
    have hv := isLocalAt_of_pole_ode hDK hPi hnd (by simpa using isLocalAt_poly hPi 0) <| by
      rw [zero_mul, add_zero, hDv, mul_add, mul_div_cancel₀ _ hιP]
      exact isLocalAt_add hPi (isLocalAt_poly hPi _) (isLocalAt_mul hPi (isLocalAt_poly hPi P) hreg)
    refine ⟨γ, 0, by dsimp [γ]; split_ifs with h <;> [exact (hS P h).2.2; exact hDK.map_zero],
      rfl, rfl, ?_, by simp⟩
    change a 1 = DK 0 + _; rw [hDK.map_zero, zero_add, ← sub_eq_zero]
    exact eq_zero_of_isLocalAt_div hPi (hPi.not_isUnit ∘ isUnit_of_dvd_one) (Q := 1)
      ((show frMap (C (a 1 - γ * (d + DK b)) * 1) / frMap P =
        ratFuncDeriv DK hDK (C d) v₀ - (greg - r₀) by rw [mul_one]; linear_combination -hDv) ▸
          isLocalAt_sub hPi (isLocalAt_deriv hDK hPi hv) hreg)
  | succ k hk ih =>
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let w := -a (k + 1) / (k * (d + DK b)); let a' (j) := if j = k then a k - DK w else a j
    obtain ⟨γ, u', hγ0, hu'0, hu'k, ha'1, ha'j⟩ := ih a' <| by
      convert hasLiouvilleForm_add hD hg
        (hasLiouvilleForm_of_deriv _ (-(frMap (C w) / frMap P ^ k))) using 1
      change (∑ j ∈ Finset.Icc 1 k, frMap (C (a' j)) / frMap P ^ j) + greg =
        (∑ j ∈ Finset.Icc 1 (k + 1), frMap (C (a j)) / frMap P ^ j) + greg + _
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext; simp; omega,
        sum_insert (by simp), hD.map_neg, div_eq_mul_inv (frMap (C w)), hD.2,
        hD.map_inv_pow hιP, ratFuncDeriv_of_poly, ratFuncDeriv_of_poly, polyDeriv_C, hDP]
      simp only [show ∀ j, frMap (C (a' j)) / frMap P ^ j = frMap (C (a j)) / frMap P ^ j -
        if j = k then frMap (C (DK w)) / frMap P ^ k else 0 from fun j => by
          dsimp [a']; split_ifs with h <;> simp [h, sub_div], sum_sub_distrib, sum_ite_eq',
        Finset.mem_Icc, hk, le_rfl, and_self, ↓reduceIte,
        show a (k + 1) = -(w * (k * (d + DK b))) by dsimp [w]; field_simp, map_neg, map_mul,
        map_natCast, div_eq_mul_inv]; ring
    refine ⟨γ, fun j => if j = k then w else if j < k then u' j else 0, hγ0,
      by simp [show 0 ≠ k by omega, show 0 < k from hk, hu'0], by simp, ?_, fun j hj => ?_⟩
    · rcases eq_or_lt_of_le hk with rfl | h
      · simp only [a', ↓reduceIte, hu'k, hDK.map_zero, zero_add] at ha'1 ⊢; linear_combination ha'1
      · simpa [a', h.ne, h] using ha'1
    · obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | h
      · simp only [Nat.succ_ne_self, not_lt_of_ge j.le_succ, ↓reduceIte, hDK.map_zero, zero_sub, w]
        field_simp
      · have hj' := ha'j j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h2
        · simp only [a', ↓reduceIte, if_neg h.ne, if_pos h, hu'k, hDK.map_zero] at hj' ⊢
          linear_combination hj'
        · simpa [a', h2.ne, h2, h.ne, h] using hj'
private lemma coeff_exp_laurent_num {DK : K → K} (hDK : IsFieldDeriv DK) (du : K) (Q : K[X]) (M k :
    ℕ) : (polyDeriv DK hDK (C du * X) Q - C ((M : K) * du) * Q).coeff k = DK (Q.coeff k) + (((k : ℤ)
    - (M : ℤ) : ℤ) : K) * du * Q.coeff k := by
  rw [coeff_sub, polyDeriv, coeff_add, coeff_mapCoeffs hDK, coeff_C_mul,
    show derivative Q * (C du * X) = C du * (derivative Q * X) by ring, coeff_C_mul]
  cases k <;> simp [coeff_derivative, sub_mul] <;> ring
private lemma natDegree_exp_num_lt {DK : K → K} (hDK : IsFieldDeriv DK) (du : K) {P : K[X]} (hPm :
    P.Monic) (hpos : 0 < P.natDegree) : (polyDeriv DK hDK (C du * X) P - C ((P.natDegree : K) * du)
    * P).natDegree < P.natDegree :=
  natDegree_lt_of_coeffs hpos fun k hk => by
    rw [coeff_exp_laurent_num]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simp [show P.coeff P.natDegree = 1 from hPm.leadingCoeff, hDK.map_one]
    · simp [coeff_eq_zero_of_natDegree_lt hgt, hDK.map_zero]
private lemma exp_laurent_deriv_poly {DK : K → K} (hDK : IsFieldDeriv DK) (du : K) (Q : K[X]) (M :
    ℕ) : ratFuncDeriv DK hDK (C du * X) (algebraMap K[X] (FractionRing K[X]) Q / (algebraMap K[X]
    (FractionRing K[X]) X) ^ M) = algebraMap K[X] (FractionRing K[X]) (polyDeriv DK hDK (C du * X) Q
    - C ((M : K) * du) * Q) / (algebraMap K[X] (FractionRing K[X]) X) ^ M := by
  have hX := frMap_ne (K := K) X_ne_zero; have hD := ratFuncDeriv_isFieldDeriv hDK (C du * X)
  change ratFuncDeriv DK hDK (C du * X) (frMap Q / frMap X ^ M) = _
  rw [div_eq_mul_inv, hD.2, hD.map_inv_pow hX, ratFuncDeriv_of_poly, ratFuncDeriv_of_poly,
    polyDeriv_X, pow_succ]; field_simp; simp only [map_sub, map_mul, map_natCast]; ring
private lemma exp_step_not_dvd_polyDeriv [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) (du : K)
    (hconst : ∀ r, ratFuncDeriv DK hDK (C du * X) r = 0 → ∃ c, r = frMap (C c))
    {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P) (hPX : P ≠ X) :
    ¬ P ∣ polyDeriv DK hDK (C du * X) P := fun ⟨Q, hQ⟩ => by
  set n := P.natDegree
  obtain ⟨c, hc⟩ := hconst (frMap P / frMap X ^ n) <| by
    rw [exp_laurent_deriv_poly, Classical.byContradiction fun h =>
      (natDegree_exp_num_lt hDK du hPm hPi.natDegree_pos).not_ge
        (natDegree_le_of_dvd ⟨Q - C ((n : K) * du), by rw [hQ]; ring⟩ h), map_zero, zero_div]
  have hPc : P = C c * X ^ n := frMap_inj <| by
    rwa [div_eq_iff (pow_ne_zero n (frMap_ne X_ne_zero)), ← map_pow, ← map_mul] at hc
  have h1 : P = X ^ n := by
    simpa [show c = 1 by simpa [hPm.leadingCoeff] using (congrArg leadingCoeff hPc).symm] using hPc
  exact (eq_or_ne n 1).elim (fun e => hPX (by rwa [e, pow_one] at h1))
    (not_irreducible_pow · (h1 ▸ hPi))
private lemma exp_trans_laurent_liouville [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) (du : K)
    (hconst : ∀ r : FractionRing K[X], ratFuncDeriv DK hDK (C du * X) r = 0 → ∃ c : K, r =
    algebraMap K[X] (FractionRing K[X]) (C c)) (A : K[X]) (N : ℕ) (hg : HasLiouvilleForm
    (ratFuncDeriv DK hDK (C du * X)) (algebraMap K[X] (FractionRing K[X]) A / (algebraMap K[X]
    (FractionRing K[X]) X) ^ N)) : ∃ (Q : K[X]) (M : ℕ) (γ : K) (m : ℕ) (c u : Fin m → K), DK γ = 0
    ∧ (∀ i, DK (c i) = 0) ∧ (∀ i, u i ≠ 0) ∧ algebraMap K[X] (FractionRing K[X]) A / (algebraMap
    K[X] (FractionRing K[X]) X) ^ N = ratFuncDeriv DK hDK (C du * X) (algebraMap K[X] (FractionRing
    K[X]) Q / (algebraMap K[X] (FractionRing K[X]) X) ^ M) + algebraMap K[X] (FractionRing K[X]) (C
    (γ * du + ∑ i : Fin m, c i * (DK (u i) / u i))) := by
  classical
  obtain ⟨v₀, m, c, u, S, γf, hc, hu, hS, hge, -, hloc⟩ := liouville_ratFunc_decomp hDK hconst hg
  have hl (P) (hm : P.Monic) (hi : Irreducible P) (hX : P ≠ X) :=
    hloc P hm hi (exp_step_not_dvd_polyDeriv hDK du hconst hm hi hX)
      ⟨A, X ^ N, ndvd_of_monic_irred_ne hm hi monic_X irreducible_X hX.symm ∘
        hi.prime.dvd_of_dvd_pow, by simp⟩
  obtain ⟨Q, M, rfl⟩ := laurent_of_forall_ne_X_isLocalAt fun P hm hi hX => (hl P hm hi hX).1
  let γ := if X ∈ S then γf X else 0
  have hSe : ∑ P ∈ S, frMap (C (γf P)) * (frMap (polyDeriv DK hDK (C du * X) P) / frMap P) =
      frMap (C (γ * du)) := by
    by_cases h : X ∈ S
    · rw [Finset.sum_eq_single X (fun P m hX => by simp [(hl P (hS P m).1 (hS P m).2.1 hX).2 m])
        (absurd h)]
      simp [γ, h, polyDeriv_X, mul_div_cancel_right₀ _ (frMap_ne (K := K) X_ne_zero)]
    · rw [Finset.sum_eq_zero fun P m =>
        by simp [(hl P (hS P m).1 (hS P m).2.1 fun e => h (e ▸ m)).2 m]]; simp [γ, h]
  refine ⟨Q, M, γ, m, c, u, ?_, hc, hu, by dsimp only at hge; rw [hge, hSe, C_add, map_add]; ring⟩
  dsimp [γ]; split_ifs with h <;> [exact (hS X h).2.2; exact hDK.map_zero]
private lemma laurent_of_exp_linear_ode [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) (du : K)
    (hconst : ∀ r : FractionRing K[X], ratFuncDeriv DK hDK (C du * X) r = 0 → ∃ c : K, r =
    algebraMap K[X] (FractionRing K[X]) (C c)) {U : FractionRing K[X]} (PA PB : K[X]) (NA NB : ℕ)
    (hode : ratFuncDeriv DK hDK (C du * X) U + (algebraMap K[X] (FractionRing K[X]) PA / (algebraMap
    K[X] (FractionRing K[X]) X) ^ NA) * U = algebraMap K[X] (FractionRing K[X]) PB / (algebraMap
    K[X] (FractionRing K[X]) X) ^ NB) : ∃ (Q : K[X]) (M : ℕ), U = algebraMap K[X] (FractionRing
    K[X]) Q / (algebraMap K[X] (FractionRing K[X]) X) ^ M :=
  laurent_of_forall_ne_X_isLocalAt fun P hm hi hX =>
    have hnd (k : ℕ) : ¬ P ∣ X ^ k :=
      ndvd_of_monic_irred_ne hm hi monic_X irreducible_X hX.symm ∘ hi.prime.dvd_of_dvd_pow
    isLocalAt_of_linear_ode hDK hi (exp_step_not_dvd_polyDeriv hDK du hconst hm hi hX)
      ⟨PA, X ^ NA, hnd NA, by simp⟩ ⟨PB, X ^ NB, hnd NB, by simp⟩ hode
private lemma ratFunc_equiv_of_trans {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K : Subfield Ω} (hK : IsDiffSubfield D K)
    {θ : Ω} (htrans : ∀ P : K[X], eval₂ K.subtype θ P = 0 → P = 0)
    (dx : K[X]) (hθ : D θ = eval₂ K.subtype θ dx) :
    let L := Subfield.closure ((K : Set Ω) ∪ {θ})
    let DK : K → K := fun x => ⟨D x.1, hK x.1 x.2⟩
    ∃ e : FractionRing K[X] ≃+* L,
      (∀ P : K[X], (e (algebraMap K[X] (FractionRing K[X]) P)).1 = eval₂ K.subtype θ P) ∧
      (∀ r : FractionRing K[X], D (e r).1 = (e (ratFuncDeriv DK (hD.restrict hK) dx r)).1) := by
  intro L DK
  let evL : K[X] →+* L := eval₂RingHom
    (Subfield.inclusion fun _ h => Subfield.subset_closure (Or.inl h))
    ⟨θ, Subfield.subset_closure (Or.inr rfl)⟩
  have hev (P) : (evL P).1 = eval₂ K.subtype θ P := P.induction_on' (fun _ _ p q => by simp [p, q])
    fun _ _ => by simp only [evL, coe_eval₂RingHom, eval₂_monomial]; rfl
  let φ : FractionRing K[X] →+* L := IsLocalization.lift fun y => Ne.isUnit fun h =>
    mem_nonZeroDivisors_iff_ne_zero.mp y.2 (htrans y.1 (hev y.1 ▸ congrArg Subtype.val h))
  have hφ (P) : (φ (frMap P)).1 = eval₂ K.subtype θ P := by rw [IsLocalization.lift_eq]; exact hev P
  refine ⟨.ofBijective φ ⟨φ.injective, fun y => by
    obtain ⟨_, ⟨r, rfl⟩, e⟩ := (Subfield.closure_le.mpr (by
      rintro z (h | rfl) <;> [exact ⟨φ (frMap (C ⟨z, h⟩)), ⟨_, rfl⟩, by simp [hφ]⟩;
        exact ⟨φ (frMap X), ⟨_, rfl⟩, by simp [hφ]⟩]) : L ≤ φ.fieldRange.map L.subtype) y.2
    exact ⟨r, Subtype.ext e⟩⟩, hφ, fun r => ?_⟩
  have hpD (P) : D (eval₂ K.subtype θ P) = eval₂ K.subtype θ (polyDeriv DK (hD.restrict hK) dx P) :=
    by rw [eval₂_polyDeriv (hD.restrict hK) hD _ (fun _ => rfl) θ P, hθ, polyDeriv, eval₂_add,
      eval₂_mul]
  obtain ⟨A, B, hB0, rfl⟩ := fr_div_rep r; change D (φ (frMap A / frMap B)).1 = (φ _).1
  simp only [ratFuncDeriv_div (DK := DK) (hD.restrict hK) dx A B hB0, map_div₀, map_sub, map_mul,
    map_pow, Subfield.coe_div, Subfield.coe_sub, Subfield.coe_mul, SubmonoidClass.coe_pow,
    hD.map_div, hφ, hpD]

end TranscendentalStep

private lemma hasLiouvilleForm_subfield_alg {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K : Subfield Ω} (hK : IsDiffSubfield D K) {θ g : Ω}
    (hLD : IsDiffSubfield D (Subfield.closure ((K : Set Ω) ∪ {θ})))
    (hconst : ∀ x ∈ Subfield.closure ((K : Set Ω) ∪ {θ}), D x = 0 → x ∈ K)
    (halg : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) (hg : g ∈ K)
    (hf : HasLiouvilleForm (fun x : Subfield.closure ((K : Set Ω) ∪ {θ}) => ⟨D x.1, hLD x.1 x.2⟩)
      ⟨g, Subfield.subset_closure (Or.inl hg)⟩) :
    HasLiouvilleForm (fun x : K => ⟨D x.1, hK x.1 x.2⟩) ⟨g, hg⟩ := by
  classical
  open IntermediateField in
  let L := Subfield.closure ((K : Set Ω) ∪ {θ})
  let _ : Algebra K L :=
    (Subfield.inclusion fun _ h => Subfield.subset_closure (Or.inl h)).toAlgebra
  let DK (x : K) : K := ⟨D x.1, hK _ x.2⟩; have hDK : IsFieldDeriv DK := hD.restrict hK
  let DL (x : L) : L := ⟨D x.1, hLD _ x.2⟩; have hDL : IsFieldDeriv DL := hD.restrict hLD
  let θL : L := ⟨θ, Subfield.subset_closure (Or.inr rfl)⟩; obtain ⟨P, hP0, hPev⟩ := halg
  have hθi : IsIntegral K θL := isAlgebraic_iff_isIntegral.mp ⟨P, hP0, Subtype.ext <|
    (show (aeval θL P).1 = eval₂ K.subtype θ P from P.induction_on'
      (fun _ _ p q => by simp [p, q]) fun _ _ => by rw [aeval_monomial, eval₂_monomial]; rfl).trans
      hPev⟩
  have hadj : adjoin K {θL} = ⊤ := eq_top_iff.mpr fun y _ =>
    let ⟨_, hw, e⟩ := (Subfield.closure_le.mpr (union_subset
      (fun z h => ⟨algebraMap K L ⟨z, h⟩, Subalgebra.algebraMap_mem _ _, rfl⟩)
      (singleton_subset_iff.mpr ⟨θL, mem_adjoin_simple_self K θL, rfl⟩)) :
      L ≤ (adjoin K {θL}).toSubfield.map L.subtype) y.2; Subtype.ext e ▸ hw
  have := adjoin.finiteDimensional hθi
  have := Module.Finite.equiv ((equivOfEq hadj).trans topEquiv).toLinearEquiv
  let E := (minpoly K θL).SplittingField; have := Algebra.IsSeparable.of_integral K E
  have : Normal K E := Normal.of_isSplittingField (minpoly K θL); have : IsGalois K E := IsGalois.mk
  have hdm {F} [Field F] [Algebra K F] {x : F} (hx : IsIntegral K x) :
      aeval x (derivative (minpoly K x)) ≠ 0 := fun h0 => (minpoly.natDegree_pos hx).ne' <|
    derivative_eq_zero.mp <| Classical.byContradiction fun h =>
      (degree_derivative_lt (minpoly.ne_zero hx)).not_ge (degree_le_of_dvd (minpoly.dvd K x h0) h)
  obtain ⟨DE, hDE, hDEc⟩ : ∃ DE : E → E, IsFieldDeriv DE ∧
      ∀ a : K, DE (algebraMap K E a) = algebraMap K E (DK a) := by
    obtain ⟨β, hβ⟩ := Field.exists_primitive_element K E
    let pb := (adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) β)).map
      ((equivOfEq hβ).trans topEquiv)
    let M := mapCoeffs DK hDK.map_zero; let μ := minpoly K pb.gen
    let evD (Q) := aeval pb.gen (M Q) -
      aeval pb.gen (derivative Q) * (aeval pb.gen (M μ) / aeval pb.gen (derivative μ))
    have hs (x) : ∃ Q : K[X], aeval pb.gen Q = x := ⟨∑ i, C (pb.basis.repr x i) * X ^ (i : ℕ),
      by simpa [pb.basis_eq_pow, Algebra.smul_def] using pb.basis.sum_repr x⟩
    have hA (A B) : evD (A + B) = evD A + evD B := by
      simp only [evD, M, mapCoeffs_add hDK, map_add]; ring
    have hM (A B) : evD (A * B) = evD A * aeval pb.gen B + aeval pb.gen A * evD B := by
      simp only [evD, M, mapCoeffs_mul hDK, derivative_mul, map_add, map_mul]; ring
    have hsp (Q : K[X]) : evD (hs (aeval pb.gen Q)).choose = evD Q := by
      let S := (hs (aeval pb.gen Q)).choose
      obtain ⟨R, hR⟩ := minpoly.dvd K pb.gen
        (show aeval pb.gen (S - Q) = 0 by rw [map_sub, (hs (aeval pb.gen Q)).choose_spec, sub_self])
      have h := hA (S - Q) Q; rw [sub_add_cancel, hR, hM, minpoly.aeval, show evD μ = 0 from
        sub_eq_zero.mpr (mul_div_cancel₀ _ (hdm (Algebra.IsIntegral.isIntegral pb.gen))).symm] at h
      simpa using h
    refine ⟨fun x => evD (hs x).choose, ⟨fun x y => ?_, fun x y => ?_⟩, fun a => by
      simpa [evD, M, mapCoeffs_C hDK] using hsp (C a)⟩ <;>
      obtain ⟨A, rfl⟩ := hs x <;> obtain ⟨B, rfl⟩ := hs y <;> dsimp only <;>
      [rw [← map_add, hsp, hsp, hsp, hA]; rw [← map_mul, hsp, hsp, hsp, hM]]
  have hσ (σ : L →ₐ[K] E) (x : L) : DE (σ x) = σ (DL x) := by
    have h1 := congrArg σ (eval₂_polyDeriv hDK hDL (algebraMap K L) (fun _ => rfl) x (minpoly K x))
    have h2 := eval₂_polyDeriv hDK hDE (algebraMap K E) hDEc (σ x) (minpoly K x)
    simp only [show ∀ Q : K[X], eval₂ (algebraMap K L) x Q = aeval x Q from fun _ => rfl,
      ← aeval_def, aeval_algHom_apply, minpoly.aeval, hDL.map_zero, hDE.map_zero, map_zero,
      map_add, map_mul] at h1 h2
    exact mul_left_cancel₀ ((map_ne_zero_iff σ σ.injective).mpr
      (hdm (Algebra.IsIntegral.isIntegral x))) (by linear_combination h1 - h2)
  let pm (τ : E ≃ₐ[K] E) : (L →ₐ[K] E) ≃ (L →ₐ[K] E) :=
    ⟨τ.toAlgHom.comp, τ.symm.toAlgHom.comp, fun _ => by ext; simp, fun _ => by ext; simp⟩
  have hfix {y : E} (h : ∀ τ : E ≃ₐ[K] E, τ y = y) : ∃ a, algebraMap K E a = y :=
    mem_bot.mp ((IsGalois.mem_bot_iff_fixed y).mpr h)
  obtain ⟨α, hα⟩ := (SplittingField.splits (minpoly K θL)).exists_eval_eq_zero <|
    (degree_map_eq_of_injective (algebraMap K E).injective _).trans_ne (minpoly.degree_pos hθi).ne'
  have : Nonempty (L →ₐ[K] E) := ⟨((algHomAdjoinIntegralEquiv K hθi).symm
    ⟨α, mem_aroots.mpr ⟨minpoly.ne_zero hθi, by rwa [aeval_def, ← eval_map]⟩⟩).comp
    (topEquiv.symm.trans (equivOfEq hadj.symm)).toAlgHom⟩
  open Finset in
  let d := Fintype.card (L →ₐ[K] E)
  have hd0 : DK (d : K)⁻¹ = 0 := by rw [hDK.map_inv, hDK.map_natCast, neg_zero, zero_div]
  rcases hf with ⟨v₀, m, cL, v, hcL, hv, hgeq⟩
  let cK (i) : K := ⟨(cL i).1, hconst _ (cL i).2 (congrArg Subtype.val (hcL i))⟩
  obtain ⟨w₀, hw₀⟩ := hfix (y := ∑ σ : L →ₐ[K] E, σ v₀) fun τ =>
    (map_sum τ _ _).trans (Fintype.sum_equiv (pm τ) _ _ fun _ => rfl)
  choose w hw using fun i => hfix (y := ∏ σ : L →ₐ[K] E, σ (v i)) fun τ =>
    (map_prod τ _ _).trans (Fintype.prod_equiv (pm τ) _ _ fun _ => rfl)
  refine ⟨(d : K)⁻¹ * w₀, m, fun i => (d : K)⁻¹ * cK i, w, fun i => by
      change DK _ = 0; have hc0 : D (cL i).1 = 0 := congrArg Subtype.val (hcL i)
      rw [hDK.map_const_mul hd0, show DK (cK i) = 0 from Subtype.ext hc0, mul_zero],
    fun i h0 => by
      obtain ⟨σ, -, h⟩ := prod_eq_zero_iff.mp ((hw i).symm.trans (by simp [h0]))
      exact hv i ((map_eq_zero_iff σ σ.injective).mp h), ?_⟩
  have := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hdE : (d : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlp (i) (s : Finset (L →ₐ[K] E)) : DE (∏ σ ∈ s, σ (v i)) / ∏ σ ∈ s, σ (v i) =
      ∑ σ ∈ s, σ (DL (v i) / v i) :=
    s.cons_induction (by simp [hDE.map_one]) fun σ t _ ih => by
    rw [prod_cons, sum_cons, hDE.logDeriv_mul ((map_ne_zero_iff σ σ.injective).mpr (hv i))
      (prod_ne_zero_iff.mpr fun ρ _ => (map_ne_zero_iff ρ ρ.injective).mpr (hv i)), ih, hσ,
      map_div₀]
  refine (algebraMap K E).injective (mul_left_cancel₀ hdE ?_)
  have hl : (d : E) * algebraMap K E ⟨g, hg⟩ = ∑ σ : L →ₐ[K] E, σ (algebraMap K L ⟨g, hg⟩) := by
    simp [AlgHom.commutes, d]
  have hcK (i) : cL i = algebraMap K L (cK i) := rfl
  have hge : algebraMap K L ⟨g, hg⟩ = DL v₀ + ∑ i, cL i * (DL (v i) / v i) := hgeq
  change _ = (d : E) * algebraMap K E (DK _ + ∑ i, _ * (DK (w i) / w i))
  simp only [hl, hge, hcK, map_add, map_sum, map_mul, AlgHom.commutes, hDK.map_const_mul hd0,
    map_inv₀, map_natCast, mul_add, mul_sum, ← mul_assoc, mul_inv_cancel₀ hdE, one_mul,
    sum_add_distrib, ← hDEc, hw₀, hDE.map_sum, hσ, map_div₀, hw, hlp]
  exact congrArg (_ + ·) sum_comm

/-- Every elementary differential tower satisfies `K ≤ L`. -/
lemma isElemTower_le {Ω : Type*} [Field Ω] {D : Ω → Ω} {K L : Subfield Ω}
    (h : IsElemTower D K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | step_alg _ _ hL | step_log _ _ _ hL | step_exp _ _ _ hL =>
    exact hL ▸ fun _ hx => Subfield.subset_closure (Or.inl hx)
  | trans _ _ h1 h2 => exact h1.trans h2

/-- Both endpoints of `IsElemTower D K L` are closed under `D`. -/
lemma isElemTower_diffSubfield {Ω : Type*} [Field Ω] {D : Ω → Ω} (hD : IsFieldDeriv D)
    {K L : Subfield Ω} (h : IsElemTower D K L) : IsDiffSubfield D K ∧ IsDiffSubfield D L := by
  have hadj {K : Subfield Ω} (hK : IsDiffSubfield D K) {θ}
      (hθ : D θ ∈ Subfield.closure ((K : Set Ω) ∪ {θ})) :
      IsDiffSubfield D (Subfield.closure ((K : Set Ω) ∪ {θ})) :=
    isDiffSubfield_closure hD <| by
      rintro y (m | rfl); exacts [Subfield.subset_closure (Or.inl (hK y m)), hθ]
  induction h with
  | refl hK => exact ⟨hK, hK⟩
  | step_alg hK _ _ hLD => exact ⟨hK, hLD⟩
  | step_log hK _ u hL _ hu _ hθ =>
    exact ⟨hK, hL ▸ hadj hK (hθ ▸ Subfield.div_mem _
      (Subfield.subset_closure (Or.inl (hK u hu))) (Subfield.subset_closure (Or.inl hu)))⟩
  | step_exp hK _ u hL _ hu hθ0 hθ =>
    exact ⟨hK, hL ▸ hadj hK ((div_eq_iff hθ0).mp hθ ▸ Subfield.mul_mem _
      (Subfield.subset_closure (Or.inl (hK u hu))) (Subfield.subset_closure (Or.inr rfl)))⟩
  | trans _ _ h1 h2 => exact ⟨h1.1, h2.2⟩

/-- Liouville representations of `g ∈ K` descend along `IsElemTower D K L`. -/
theorem liouville_theorem_form {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K L : Subfield Ω} (htower : IsElemTower D K L)
    {g : Ω} (hg : g ∈ K)
    (hLform : HasLiouvilleForm
      (fun x : L => (⟨D x.1, (isElemTower_diffSubfield hD htower).2 x.1 x.2⟩ : L))
      ⟨g, isElemTower_le htower hg⟩) :
    HasLiouvilleForm
      (fun x : K => (⟨D x.1, (isElemTower_diffSubfield hD htower).1 x.1 x.2⟩ : K))
      ⟨g, hg⟩ := by
  have pull {K : Subfield Ω} (hK : IsDiffSubfield D K) {θ}
      (hLD : IsDiffSubfield D (Subfield.closure ((K : Set Ω) ∪ {θ})))
      (hc0 : ∀ x ∈ Subfield.closure ((K : Set Ω) ∪ {θ}), D x = 0 → x ∈ K)
      (hna : ¬ ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) (dx : K[X])
      (hdx : D θ = eval₂ K.subtype θ dx) {g} (hg : g ∈ K)
      (hf : HasLiouvilleForm (fun x : Subfield.closure ((K : Set Ω) ∪ {θ}) => ⟨D x.1, hLD x.1 x.2⟩)
        ⟨g, Subfield.subset_closure (Or.inl hg)⟩) :
      (∀ r, ratFuncDeriv _ (hD.restrict hK) dx r = 0 → ∃ c, r = frMap (C c)) ∧
        HasLiouvilleForm (ratFuncDeriv _ (hD.restrict hK) dx) (frMap (C ⟨g, hg⟩)) := by
    obtain ⟨e, ep, eD⟩ := ratFunc_equiv_of_trans hD hK
      (fun P h => Classical.byContradiction fun n => hna ⟨P, n, h⟩) dx hdx
    have cD (r) : e (ratFuncDeriv _ (hD.restrict hK) dx r) = ⟨D (e r).1, hLD _ (e r).2⟩ :=
      Subtype.ext (eD r).symm
    refine ⟨fun r hr => ⟨⟨(e r).1, hc0 _ (e r).2 (by rw [eD, hr, map_zero]; rfl)⟩,
      e.injective (Subtype.ext (by simp [ep]))⟩, let ⟨v₀, m, c, v, hc, hv, he⟩ := hf
      ⟨e.symm v₀, m, e.symm ∘ c, e.symm ∘ v, fun i => e.injective (by simp [cD, hc i]),
        fun i h => hv i (by simpa using congrArg e h), e.injective <| by
          have eg : e (frMap (C ⟨g, hg⟩)) = ⟨g, Subfield.subset_closure (Or.inl hg)⟩ :=
            Subtype.ext (by rw [ep, eval₂_C]; rfl)
          simpa [eg, cD] using he⟩⟩
  induction htower generalizing g with
  | refl => exact hLform
  | step_alg hK _ hL hLD hconst halg =>
    subst hL; exact hasLiouvilleForm_subfield_alg hD hK hLD hconst halg hg hLform
  | @step_log K L hK θ u hL hconst hu hu0 hθ =>
    have hLD := (isElemTower_diffSubfield hD (.step_log hK θ u hL hconst hu hu0 hθ)).2
    have hf : HasLiouvilleForm (fun x : L => ⟨D x.1, hLD x.1 x.2⟩) ⟨g, _⟩ := hLform
    subst hL; by_cases halg : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0
    · exact hasLiouvilleForm_subfield_alg hD hK hLD hconst halg hg hf
    · have hDK := hD.restrict hK; let d : K := ⟨D u, hK u hu⟩ / ⟨u, hu⟩
      obtain ⟨hcr, hgf⟩ := pull hK hLD hconst halg (C d) (by rw [eval₂_C]; exact hθ) hg hf
      obtain ⟨Q, m, c, w, hc, hw, hQ⟩ := log_trans_poly_liouville hDK d hcr hgf
      have hcf (k) : (polyDeriv _ hDK (C d) Q).coeff k =
          (hD.restrict hK |> fun _ => (⟨D (Q.coeff k).1, hK _ (Q.coeff k).2⟩ : K)) +
            (k + 1 : K) * Q.coeff (k + 1) * d := by
        simp only [polyDeriv, coeff_add, coeff_mapCoeffs hDK, coeff_mul_C, coeff_derivative]; ring
      have hle : Q.natDegree ≤ 1 := not_lt.mp fun hgt => by
        obtain ⟨k, hk⟩ : ∃ k, Q.natDegree = k + 2 := ⟨Q.natDegree - 2, by omega⟩
        have hcn : (⟨D (Q.coeff (k + 2)).1, hK _ (Q.coeff (k + 2)).2⟩ : K) = 0 := by
          simpa [hcf, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k + 3)] using
            (congrArg (coeff · (k + 2)) hQ).symm
        have h1 := (congrArg (coeff · (k + 1)) hQ).symm
        simp only [coeff_add, coeff_C_succ, add_zero, hcf] at h1; push_cast at h1
        have hDp := polyDeriv_isFieldDeriv hDK (C d)
        obtain ⟨a, ha⟩ := hcr (frMap (C ((k + 2 : K) * Q.coeff (k + 2)) * X + C (Q.coeff (k + 1))))
          (by rw [ratFuncDeriv_of_poly, hDp.1, hDp.2, polyDeriv_C, polyDeriv_X, polyDeriv_C,
                hDK.map_const_mul (by simpa using hDK.map_natCast (k + 2)), hcn, mul_zero, C_0,
                zero_mul, zero_add, ← C_mul, ← C_add, show _ + _ = (0 : K) by
                  linear_combination h1, C_0, map_zero])
        exact (hk ▸ leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hgt) : Q.coeff (k + 2) ≠ 0)
          ((by simpa using congrArg (coeff · 1) (frMap_inj ha) : _ ∨ _).resolve_left
            (by exact_mod_cast (show k + 2 ≠ 0 by omega)))
      have hc1 := (congrArg (coeff · 1) hQ).symm
      simp only [coeff_add, coeff_C_succ, hcf,
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < 2), mul_zero, zero_mul,
        add_zero] at hc1
      have hc0 := congrArg (coeff · 0) hQ; simp only [coeff_C_zero, coeff_add, hcf] at hc0
      exact add_sub_cancel (Q.coeff 1 * d) ⟨g, hg⟩ ▸ hasLiouvilleForm_add hDK
        ⟨0, 1, fun _ => Q.coeff 1, fun _ => ⟨u, hu⟩, fun _ => hc1,
          fun _ => Subtype.coe_ne_coe.mp hu0, by simp [hD.map_zero, d]; rfl⟩
        ⟨Q.coeff 0, m, c, w, hc, hw, by push_cast at hc0; linear_combination hc0⟩
  | @step_exp K L hK θ u hL hconst hu hθ0 hθ =>
    have hLD := (isElemTower_diffSubfield hD (.step_exp hK θ u hL hconst hu hθ0 hθ)).2
    have hf : HasLiouvilleForm (fun x : L => ⟨D x.1, hLD x.1 x.2⟩) ⟨g, _⟩ := hLform
    subst hL; by_cases halg : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0
    · exact hasLiouvilleForm_subfield_alg hD hK hLD hconst halg hg hf
    · have hDK := hD.restrict hK; let du : K := ⟨D u, hK u hu⟩
      obtain ⟨hcr, hgf⟩ := pull hK hLD hconst halg (C du * X)
        (by simp [(div_eq_iff hθ0).mp hθ, du]) hg hf
      obtain ⟨Q, M, γ, m, c, w, hγ, hc, hw, heq⟩ :=
        exp_trans_laurent_liouville hDK du hcr (C ⟨g, hg⟩) 0 (by simpa using hgf)
      have hX := pow_ne_zero M (frMap_ne (K := K) X_ne_zero)
      rw [pow_zero, div_one, exp_laurent_deriv_poly, div_add' _ _ _ hX, eq_div_iff hX, ← map_pow,
        ← map_mul, ← map_mul, ← map_add] at heq
      have hcm := congrArg (coeff · M) (frMap_inj heq)
      simp only [coeff_C_mul_X_pow, ↓reduceIte, coeff_add, coeff_exp_laurent_num, sub_self,
        Int.cast_zero, zero_mul, add_zero] at hcm
      exact ⟨Q.coeff M + γ * ⟨u, hu⟩, m, c, w, hc, hw, by
        rw [hDK.1]; dsimp only; rw [hDK.map_const_mul hγ]; linear_combination hcm⟩
  | trans h1 _ ih1 ih2 => exact ih1 hg (ih2 (isElemTower_le h1 hg) hLform)

/-- Liouville's theorem on elementary integrals in characteristic zero. -/
theorem liouville_theorem {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K L : Subfield Ω} (htower : IsElemTower D K L)
    {g y : Ω} (hg : g ∈ K) (hy : y ∈ L) (hgy : D y = g) :
    ∃ (v₀ : Ω) (m : ℕ) (c v : Fin m → Ω),
      v₀ ∈ K ∧ (∀ i, c i ∈ K ∧ D (c i) = 0) ∧ (∀ i, v i ∈ K ∧ v i ≠ 0) ∧
      g = D v₀ + ∑ i : Fin m, c i * (D (v i) / v i) := by
  let DL (x : L) : L := ⟨D x.1, (isElemTower_diffSubfield hD htower).2 x.1 x.2⟩
  have he : (⟨g, isElemTower_le htower hg⟩ : L) = DL ⟨y, hy⟩ := Subtype.ext hgy.symm
  rcases liouville_theorem_form hD htower hg (he ▸ hasLiouvilleForm_of_deriv DL ⟨y, hy⟩) with
    ⟨v₀, m, c, v, hc, hv, hgeq⟩
  exact ⟨v₀, m, fun i => c i, fun i => v i, v₀.2, fun i => ⟨(c i).2, congrArg Subtype.val (hc i)⟩,
    fun i => ⟨(v i).2, fun h => hv i (Subtype.ext h)⟩, by simpa using congrArg Subtype.val hgeq⟩
private lemma exists_min_monic_ann {Ω : Type*} [Field Ω] {K : Subfield Ω} {θ : Ω}
    (hex : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) :
    ∃ P : K[X], P.Monic ∧ 0 < P.natDegree ∧ eval₂ K.subtype θ P = 0 ∧
      ∀ Q : K[X], Q.natDegree < P.natDegree → eval₂ K.subtype θ Q = 0 → Q = 0 :=
  have hi : IsIntegral K θ := isAlgebraic_iff_isIntegral.mp hex
  ⟨minpoly K θ, minpoly.monic hi, minpoly.natDegree_pos hi, minpoly.aeval K θ, fun _ h hQ =>
    Classical.byContradiction fun h0 => h.not_ge (natDegree_le_of_dvd (minpoly.dvd K θ hQ) h0)⟩
private lemma isDiffSubfield_of_alg {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K : Subfield Ω} (hK : IsDiffSubfield D K) {θ : Ω}
    (halg : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) :
    IsDiffSubfield D (Subfield.closure ((K : Set Ω) ∪ {θ})) := by
  obtain ⟨P, -, hpos, hPev, hmin⟩ := exists_min_monic_ann halg; have hDK := hD.restrict hK
  have hdP : eval₂ K.subtype θ (derivative P) ≠ 0 :=
    fun h => hpos.ne' (derivative_eq_zero.mp (hmin _ (natDegree_derivative_lt hpos.ne') h))
  have hrel := eval₂_polyDeriv hDK hD K.subtype (fun _ => rfl) θ P; rw [hPev, hD.map_zero] at hrel
  let L := Subfield.closure ((K : Set Ω) ∪ {θ})
  open Subfield in
  have hmem (Q : K[X]) : eval₂ K.subtype θ Q ∈ L :=
    Q.induction_on' (fun _ _ a b => by rw [eval₂_add]; exact L.add_mem a b) fun k a => by
      rw [eval₂_monomial]; exact L.mul_mem (subset_closure (Or.inl a.2))
        (L.pow_mem (subset_closure (Or.inr rfl)) k)
  refine isDiffSubfield_closure hD fun y hy =>
    hy.elim (fun m => subset_closure (Or.inl (hK y m))) ?_
  rintro rfl
  rw [show D y = -eval₂ K.subtype y (mapCoeffs _ hDK.map_zero P) / eval₂ K.subtype y (derivative P)
    from (eq_div_iff hdP).mpr (by linear_combination -hrel)]
  exact L.div_mem (L.neg_mem (hmem _)) (hmem _)
private lemma isElemTower_sup_right {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} (hD :
    IsFieldDeriv D) {K₀ L M : Subfield Ω} (hconst : ∀ x, D x = 0 → x ∈ K₀) (hKM : K₀ ≤ M) (hMD :
    IsDiffSubfield D M) (ht : IsElemTower D K₀ L) : IsElemTower D M (M ⊔ L) := by
  open Subfield in
  have hcl {X A : Subfield Ω} (θ : Ω) (h : A ≤ X) :
      X ⊔ Subfield.closure ((A : Set Ω) ∪ {θ}) = Subfield.closure ((X : Set Ω) ∪ {θ}) :=
    le_antisymm (sup_le (fun _ m => subset_closure (Or.inl m)) <| closure_le.mpr <|
      union_subset (fun _ m => subset_closure (Or.inl (h m)))
        (singleton_subset_iff.mpr (subset_closure (Or.inr rfl))))
      (closure_le.mpr <| union_subset (le_sup_left : X ≤ _) <| singleton_subset_iff.mpr <|
        le_sup_right (a := X) (subset_closure (Or.inr rfl)))
  induction ht generalizing M with
  | refl => simpa only [sup_of_le_left hKM] using .refl hMD
  | step_alg _ θ hB _ _ halg =>
    obtain ⟨P, hP0, hPev⟩ := halg
    have hM : ∃ Q : M[X], Q ≠ 0 ∧ eval₂ M.subtype θ Q = 0 :=
      ⟨P.map (inclusion hKM), Polynomial.map_ne_zero hP0, by rwa [eval₂_map]⟩
    exact hB ▸ hcl θ hKM ▸ .step_alg hMD θ rfl (isDiffSubfield_of_alg hD hMD hM)
      (fun _ _ h => hKM (hconst _ h)) hM
  | step_log _ θ u hB _ hu hu0 hθ =>
    exact hB ▸ hcl θ hKM ▸ .step_log hMD θ u rfl (fun _ _ h => hKM (hconst _ h)) (hKM hu) hu0 hθ
  | step_exp _ θ u hB _ hu hθ0 hθ =>
    exact hB ▸ hcl θ hKM ▸ .step_exp hMD θ u rfl (fun _ _ h => hKM (hconst _ h)) (hKM hu) hθ0 hθ
  | trans h1 h2 ih1 ih2 =>
    have h1' := ih1 hconst hKM hMD
    simpa [sup_assoc, sup_of_le_right (isElemTower_le h2)] using h1'.trans
      (ih2 (fun _ h => isElemTower_le h1 (hconst _ h)) le_sup_right
        (isElemTower_diffSubfield hD h1').2)
private lemma hasLiouvilleForm_of_elem_primitive {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} (hD
    : IsFieldDeriv D) {K₀ K L : Subfield Ω} (hconst_all : ∀ x : Ω, D x = 0 → x ∈ K₀) (hK₀K : K₀ ≤ K)
    (hKD : IsDiffSubfield D K) (hL : IsElemTower D K₀ L) {g y : Ω} (hg : g ∈ K) (hy : y ∈ L) (hgy :
    D y = g) : HasLiouvilleForm (fun x : K => (⟨D x.1, hKD x.1 x.2⟩ : K)) ⟨g, hg⟩ := by
  have hKL := isElemTower_sup_right hD hconst_all hK₀K hKD hL
  let DM (x : (K ⊔ L : Subfield Ω)) : (K ⊔ L : Subfield Ω) :=
    ⟨D x.1, (isElemTower_diffSubfield hD hKL).2 x.1 x.2⟩
  exact liouville_theorem_form hD hKL hg ((Subtype.ext hgy.symm :
    (⟨g, isElemTower_le hKL hg⟩ : (K ⊔ L : Subfield Ω)) = DM ⟨y, le_sup_right (a := K) hy⟩) ▸
      hasLiouvilleForm_of_deriv DM _)
private lemma log_transcendental_of_no_deriv {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K : Subfield Ω} (hK : IsDiffSubfield D K)
    {θ d : Ω} (hd : d ∈ K) (hθ : D θ = d) (hno : ¬ ∃ y ∈ K, D y = d) :
    ∀ P : K[X], eval₂ K.subtype θ P = 0 → P = 0 := fun P₀ hP₀ =>
  Classical.byContradiction fun h0 => by
    obtain ⟨P, hPm, hpos, hPev, hmin⟩ := exists_min_monic_ann ⟨P₀, h0, hP₀⟩
    have hDK := hD.restrict hK
    obtain ⟨k, hk⟩ : ∃ k, P.natDegree = k + 1 := ⟨P.natDegree - 1, by omega⟩
    have hc := congrArg (fun R : K[X] => (R.coeff k).1) <| hmin _
      (natDegree_log_polyDeriv_lt hDK ⟨d, hd⟩ hPm hpos) <| by
        simpa [polyDeriv, hPev, hD.map_zero, hθ] using
          (eval₂_polyDeriv hDK hD K.subtype (fun _ => rfl) θ P).symm
    have h1 : P.coeff (k + 1) = 1 := hk ▸ hPm.leadingCoeff
    simp only [polyDeriv, coeff_zero, ZeroMemClass.coe_zero, coeff_add, coeff_mapCoeffs hDK,
      coeff_mul_C, coeff_derivative, h1, one_mul, Subfield.coe_add, Subfield.coe_mul,
      OneMemClass.coe_one] at hc
    have hn0 : (k + 1 : Ω) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    exact hno ⟨-(k + 1 : Ω)⁻¹ * (P.coeff k).1,
      K.mul_mem (K.neg_mem (K.inv_mem (K.add_mem (natCast_mem K k) K.one_mem))) (P.coeff k).2, by
      rw [hD.map_const_mul (by simp [hD.map_neg, hD.map_inv, hD.1, hD.map_natCast, hD.map_one])]
      exact mul_left_cancel₀ hn0 (by rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn0]
                                     linear_combination -hc)⟩
private lemma exp_transcendental_of_no_logDeriv {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K : Subfield Ω} (hK : IsDiffSubfield D K)
    {θ du : Ω} (hdu : du ∈ K) (hθ0 : θ ≠ 0) (hθ : D θ = du * θ)
    (hno : ∀ n : ℕ, 1 ≤ n → ¬ ∃ y ∈ K, y ≠ 0 ∧ D y / y = (n : Ω) * du) :
    ∀ P : K[X], eval₂ K.subtype θ P = 0 → P = 0 := fun P₀ hP₀ =>
  Classical.byContradiction fun h0 => by
    obtain ⟨P, hPm, hpos, hPev, hmin⟩ := exists_min_monic_ann ⟨P₀, h0, hP₀⟩
    have hDK := hD.restrict hK; set n := P.natDegree
    have hy0 : (P.coeff 0).1 ≠ 0 := fun hc0 => by
      obtain ⟨R, hR⟩ := X_dvd_iff.mpr (Subtype.ext hc0)
      have hR0 := right_ne_zero_of_mul (hR ▸ hPm.ne_zero)
      exact hR0 <| hmin R (by have := natDegree_mul X_ne_zero hR0; simp [← hR] at this; omega)
        ((mul_eq_zero.mp (by simpa [hR] using hPev)).resolve_left hθ0)
    have hc := (congrArg (fun R : K[X] => (R.coeff 0).1) <| hmin _
      (natDegree_exp_num_lt hDK ⟨du, hdu⟩ hPm hpos) (by
        simpa [polyDeriv, hPev, hD.map_zero, hθ] using
          (eval₂_polyDeriv hDK hD K.subtype (fun _ => rfl) θ P).symm)).symm.trans
      (congrArg Subtype.val (coeff_exp_laurent_num hDK ⟨du, hdu⟩ P n 0))
    simp only [coeff_zero, ZeroMemClass.coe_zero, Nat.cast_zero, zero_sub, Int.cast_neg,
      Int.cast_natCast, Subfield.coe_add, Subfield.coe_mul, Subfield.coe_neg] at hc
    rw [show ((n : K) : Ω) = n from map_natCast K.subtype n] at hc
    exact hno n hpos ⟨_, (P.coeff 0).2, hy0, (div_eq_iff hy0).mpr (by linear_combination -hc)⟩

/-- One-variable elementary holomorphic germs at `z₀`. -/
inductive IsElementaryAt : (ℂ → ℂ) → ℂ → Prop
  | const (c : ℂ) (z₀ : ℂ) : IsElementaryAt (fun _ => c) z₀
  | id (z₀ : ℂ) : IsElementaryAt (fun z => z) z₀
  | exp (z₀ : ℂ) : IsElementaryAt Complex.exp z₀
  | log {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.slitPlane) : IsElementaryAt Complex.log z₀
  | add {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → IsElementaryAt (fun z => g z + h z) z₀
  | sub {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → IsElementaryAt (fun z => g z - h z) z₀
  | mul {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → IsElementaryAt (fun z => g z * h z) z₀
  | div {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → h z₀ ≠ 0 →
      IsElementaryAt (fun z => g z / h z) z₀
  | comp {f g : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt f (g z₀) → IsElementaryAt g z₀ → IsElementaryAt (fun z => f (g z)) z₀
  | congr {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → g =ᶠ[𝓝 z₀] h → IsElementaryAt h z₀

/-- Two-variable elementary holomorphic germs at `p₀`. -/
inductive IsElementary2At : (ℂ × ℂ → ℂ) → ℂ × ℂ → Prop
  | const (c : ℂ) (p₀ : ℂ × ℂ) : IsElementary2At (fun _ => c) p₀
  | fst (p₀ : ℂ × ℂ) : IsElementary2At Prod.fst p₀
  | snd (p₀ : ℂ × ℂ) : IsElementary2At Prod.snd p₀
  | add {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → IsElementary2At (fun p => f p + g p) p₀
  | sub {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → IsElementary2At (fun p => f p - g p) p₀
  | mul {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → IsElementary2At (fun p => f p * g p) p₀
  | div {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → g p₀ ≠ 0 →
      IsElementary2At (fun p => f p / g p) p₀
  | comp₁ {φ : ℂ → ℂ} {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementaryAt φ (f p₀) → IsElementary2At f p₀ → IsElementary2At (fun p => φ (f p)) p₀
  | congr {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → f =ᶠ[𝓝 p₀] g → IsElementary2At g p₀

/-- One-variable elementary germ at `0` via analytic continuation. -/
def IsElementaryAnalytic (g : ℂ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, h =ᶠ[𝓝 0] g ∧
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ h U ∧ ∃ z₁ ∈ U, IsElementaryAt h z₁

/-- Two-variable elementary germ at `(0, 0)` via analytic continuation. -/
def IsElementary2Analytic (f : ℂ × ℂ → ℂ) : Prop :=
  ∃ h : ℂ × ℂ → ℂ, h =ᶠ[𝓝 (0, 0)] f ∧
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ IsPreconnected U ∧ ((0 : ℂ), (0 : ℂ)) ∈ U ∧
      AnalyticOnNhd ℂ h U ∧ ∃ p₁ ∈ U, IsElementary2At h p₁

/-- Picard sequence at `(0, 0)` for `y'(t) = f(t, y(t))`, `y(0) = 0`. -/
def IsPicardSeq (f : ℂ × ℂ → ℂ) (φ : ℕ → ℂ → ℂ) : Prop :=
  (φ 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ)) ∧
    ∀ k : ℕ, φ (k + 1) 0 = 0 ∧ ∀ᶠ t in 𝓝 0, HasDerivAt (φ (k + 1)) (f (t, φ k t)) t

/-- Every one-variable elementary germ is analytic at `z₀`. -/
lemma IsElementaryAt.analyticAt {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsElementaryAt g z₀) :
    AnalyticAt ℂ g z₀ :=
  hg.rec (fun _ _ => analyticAt_const) (fun _ => analyticAt_id) (fun _ => analyticAt_cexp)
    (fun h => analyticAt_clog h) (fun _ _ => AnalyticAt.add) (fun _ _ => AnalyticAt.sub)
    (fun _ _ => AnalyticAt.mul) (fun _ _ h a b => a.div b h) (fun _ _ => AnalyticAt.comp)
    fun _ e a => a.congr e

/-- Every two-variable elementary germ is analytic at `p₀`. -/
lemma IsElementary2At.analyticAt {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} (hf : IsElementary2At f p₀) :
    AnalyticAt ℂ f p₀ :=
  hf.rec (fun _ _ => analyticAt_const) (fun _ => analyticAt_fst) (fun _ => analyticAt_snd)
    (fun _ _ => AnalyticAt.add) (fun _ _ => AnalyticAt.sub) (fun _ _ => AnalyticAt.mul)
    (fun _ _ h a b => a.div b h) (fun h _ => h.analyticAt.comp) fun _ e a => a.congr e

/-- Direct elementary germs at `0` satisfy `IsElementaryAnalytic`. -/
lemma IsElementaryAt.isElementaryAnalytic {g : ℂ → ℂ} (hg : IsElementaryAt g 0) :
    IsElementaryAnalytic g :=
  let ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hg.analyticAt.eventually_analyticAt
  ⟨g, .rfl, _, Metric.isOpen_ball, (convex_ball 0 r).isPreconnected, Metric.mem_ball_self hr,
    fun _ hz => hb hz, 0, Metric.mem_ball_self hr, hg⟩

/-- Direct elementary germs at `(0, 0)` satisfy `IsElementary2Analytic`. -/
lemma IsElementary2At.isElementary2Analytic {f : ℂ × ℂ → ℂ} (hf : IsElementary2At f (0, 0)) :
    IsElementary2Analytic f :=
  let ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hf.analyticAt.eventually_analyticAt
  ⟨f, .rfl, _, Metric.isOpen_ball, (convex_ball (0, 0) r).isPreconnected, Metric.mem_ball_self hr,
    fun _ hp => hb hp, (0, 0), Metric.mem_ball_self hr, hf⟩
private lemma IsElementaryAt.neg {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsElementaryAt g z₀) : IsElementaryAt
    (fun z => -g z) z₀ :=
  ((const 0 z₀).sub hg).congr (Eventually.of_forall fun z => zero_sub (g z))
private lemma IsElementaryAt.pow {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsElementaryAt g z₀) :
    ∀ n : ℕ, IsElementaryAt (fun z => g z ^ n) z₀
  | 0 => (const 1 z₀).congr (by simp)
  | n + 1 => ((hg.pow n).mul hg).congr (by simp [pow_succ])
private lemma IsElementaryAt.finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, IsElementaryAt (f i) z₀) : IsElementaryAt (fun z => ∑ i ∈ s, f i z) z₀ := by
  induction s using Finset.cons_induction with
  | empty => exact (const 0 z₀).congr (by simp)
  | cons a s h ih => exact ((hf a (s.mem_cons_self a)).add
      (ih fun _ m => hf _ (Finset.mem_cons_of_mem m))).congr (by simp [Finset.sum_cons h])
private lemma IsElementaryAt.finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, IsElementaryAt (f i) z₀) : IsElementaryAt (fun z => ∏ i ∈ s, f i z) z₀ := by
  induction s using Finset.cons_induction with
  | empty => exact (const 1 z₀).congr (by simp)
  | cons a s h ih => exact ((hf a (s.mem_cons_self a)).mul
      (ih fun _ m => hf _ (Finset.mem_cons_of_mem m))).congr (by simp [Finset.prod_cons h])
private lemma IsElementaryAt.poly (P : ℂ[X]) (z₀ : ℂ) : IsElementaryAt (fun z => eval z P) z₀ :=
  (finset_sum _ _ z₀ fun k _ => (const _ z₀).mul ((id z₀).pow k)).congr
    (Eventually.of_forall fun z => (eval_eq_sum_range (p := P) z).symm)
private lemma poly_analyticAt (P : ℂ[X]) (z₀ : ℂ) : AnalyticAt ℂ (fun z => eval z P) z₀ :=
  (IsElementaryAt.poly P z₀).analyticAt
private lemma IsElementaryAt.log_one_sub_div {p : ℂ} :
    IsElementaryAt (fun z => Complex.log (1 - z / p)) 0 :=
  comp (log (by simp [one_mem_slitPlane])) <| (const 1 0).sub <|
    ((id 0).mul (const p⁻¹ 0)).congr (by simp [div_eq_mul_inv])
private lemma IsElementary2At.pow {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} (hf : IsElementary2At f p₀) :
    ∀ n : ℕ, IsElementary2At (fun p => f p ^ n) p₀
  | 0 => (const 1 p₀).congr (by simp)
  | n + 1 => ((hf.pow n).mul hf).congr (by simp [pow_succ])
private lemma IsElementary2At.finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ × ℂ → ℂ)
    (p₀ : ℂ × ℂ) (hf : ∀ i ∈ s, IsElementary2At (f i) p₀) :
    IsElementary2At (fun p => ∏ i ∈ s, f i p) p₀ := by
  induction s using Finset.cons_induction with
  | empty => exact (const 1 p₀).congr (by simp)
  | cons a s h ih => exact ((hf a (s.mem_cons_self a)).mul
      (ih fun _ m => hf _ (Finset.mem_cons_of_mem m))).congr (by simp [Finset.prod_cons h])
private lemma IsElementary2At.of_fst {g : ℂ → ℂ} {p₀ : ℂ × ℂ} (hg : IsElementaryAt g p₀.1) :
    IsElementary2At (fun p => g p.1) p₀ :=
  comp₁ hg (fst p₀)

/-- Subring of holomorphic germs at `z₀` in `Filter.Germ (𝓝 z₀) ℂ`. -/
def holGermSubring (z₀ : ℂ) : Subring (Filter.Germ (𝓝 z₀) ℂ) where
  carrier := { x | ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ (g : Filter.Germ (𝓝 z₀) ℂ) = x }
  mul_mem' := fun ⟨g₁, hg₁, e₁⟩ ⟨g₂, hg₂, e₂⟩ =>
    ⟨fun z => g₁ z * g₂ z, hg₁.mul hg₂, e₁ ▸ e₂ ▸ rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := fun ⟨g₁, hg₁, e₁⟩ ⟨g₂, hg₂, e₂⟩ =>
    ⟨fun z => g₁ z + g₂ z, hg₁.add hg₂, e₁ ▸ e₂ ▸ rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := fun ⟨g, hg, e⟩ => ⟨fun z => -g z, hg.neg, e ▸ rfl⟩

/-- The holomorphic germ ring `holGermSubring z₀` is a domain. -/
instance (z₀ : ℂ) : IsDomain (holGermSubring z₀) :=
  @NoZeroDivisors.to_isDomain (holGermSubring z₀) _
    ⟨⟨0, 1, fun h => zero_ne_one
      (Germ.coe_eq.mp (congrArg Subtype.val h) : (fun _ => (0 : ℂ)) =ᶠ[𝓝 z₀] _).self_of_nhds⟩⟩
    ⟨fun {a b} hab =>
      Exists.elim a.2 fun g₁ h1 => Exists.elim b.2 fun g₂ h2 =>
      have hmul : (fun z => g₁ z * g₂ z) =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) := Germ.coe_eq.mp <|
        (congrArg₂ (· * ·) h1.2 h2.2).trans (congrArg Subtype.val hab)
      h1.1.eventually_eq_zero_or_eventually_ne_zero.imp
        (fun h10 => Subtype.ext (h1.2.symm.trans (Germ.coe_eq.mpr h10))) fun h10 =>
        Subtype.ext <| h2.2.symm.trans <| Germ.coe_eq.mpr <|
          h2.1.eventually_eq_zero_or_eventually_ne_zero.resolve_right fun h20 =>
            Exists.elim
              (h10.and (h20.and (eventually_nhdsWithin_of_eventually_nhds hmul))).exists
              fun _ hz => mul_ne_zero hz.1 hz.2.1 hz.2.2⟩

/-- Meromorphic stalk field at `z₀`, fraction field of `holGermSubring z₀`. -/
def MeroGerm (z₀ : ℂ) : Type := FractionRing (holGermSubring z₀)

/-- Field structure on the meromorphic stalk `MeroGerm z₀`. -/
noncomputable instance (z₀ : ℂ) : Field (MeroGerm z₀) :=
  inferInstanceAs (Field (FractionRing (holGermSubring z₀)))

/-- Algebra structure of `holGermSubring z₀` on `MeroGerm z₀`. -/
noncomputable instance (z₀ : ℂ) : Algebra (holGermSubring z₀) (MeroGerm z₀) :=
  inferInstanceAs (Algebra (holGermSubring z₀) (FractionRing (holGermSubring z₀)))

/-- `MeroGerm z₀` is the fraction ring of `holGermSubring z₀`. -/
instance (z₀ : ℂ) : IsFractionRing (holGermSubring z₀) (MeroGerm z₀) :=
  Localization.isLocalization
private instance instCharZeroMeroGerm (z₀ : ℂ) : CharZero (MeroGerm z₀) :=
  charZero_of_inj_zero fun n hn => by
    let ι := algebraMap (holGermSubring z₀) (MeroGerm z₀)
    rw [← map_natCast ι, ← map_zero ι] at hn
    exact Nat.cast_eq_zero.mp (Germ.coe_eq.mp (congrArg Subtype.val
      (IsFractionRing.injective (holGermSubring z₀) (MeroGerm z₀) hn)) :
      (fun _ => (n : ℂ)) =ᶠ[𝓝 z₀] fun _ => 0).self_of_nhds

/-- Image of an analytic germ `g` at `z₀` in `MeroGerm z₀` (else `0`). -/
noncomputable def toMero (z₀ : ℂ) (g : ℂ → ℂ) : MeroGerm z₀ :=
  open scoped Classical in
  if hg : AnalyticAt ℂ g z₀ then
    algebraMap (holGermSubring z₀) (MeroGerm z₀) ⟨(g : Filter.Germ (𝓝 z₀) ℂ), g, hg, rfl⟩
  else 0
private lemma toMero_congr {z₀ : ℂ} {g h : ℂ → ℂ} (heq : g =ᶠ[𝓝 z₀] h) : toMero z₀ g = toMero z₀ h
    := by
  by_cases hg : AnalyticAt ℂ g z₀
  · simp only [toMero, dif_pos hg, dif_pos (hg.congr heq)]
    exact congrArg _ (Subtype.ext (Germ.coe_eq.mpr heq))
  · simp [toMero, hg, show ¬ AnalyticAt ℂ h z₀ from fun hh => hg (hh.congr heq.symm)]
private lemma toMero_eq_zero_iff {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) : toMero z₀ g = 0 ↔ g
    =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) := by
  rw [toMero, dif_pos hg, ← map_zero (algebraMap (holGermSubring z₀) _),
    (IsFractionRing.injective (holGermSubring z₀) (MeroGerm z₀)).eq_iff, Subtype.ext_iff]
  exact Germ.coe_eq
private lemma toMero_ne_zero_of_eval {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (h0 : g z₀ ≠ 0) :
    toMero z₀ g ≠ 0 :=
  fun h => h0 ((toMero_eq_zero_iff hg).mp h).self_of_nhds
private lemma toMero_zero (z₀ : ℂ) : toMero z₀ (fun _ => (0 : ℂ)) = 0 := by
  rw [toMero, dif_pos analyticAt_const]; exact map_zero _
private lemma toMero_one (z₀ : ℂ) : toMero z₀ (fun _ => (1 : ℂ)) = 1 := by
  rw [toMero, dif_pos analyticAt_const]; exact map_one _
private lemma toMero_add {z₀ : ℂ} {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀) :
    toMero z₀ (fun z => g z + h z) = toMero z₀ g + toMero z₀ h := by
  simp only [toMero, dif_pos (hg.fun_add hh), dif_pos hg, dif_pos hh, ← map_add]; rfl
private lemma toMero_neg {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) : toMero z₀ (fun z => -g z) =
    -toMero z₀ g := by
  simp only [toMero, dif_pos hg.fun_neg, dif_pos hg, ← map_neg]; rfl
private lemma toMero_sub {z₀ : ℂ} {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀) :
    toMero z₀ (fun z => g z - h z) = toMero z₀ g - toMero z₀ h := by
  simp only [sub_eq_add_neg, toMero_add hg hh.fun_neg, toMero_neg hh]
private lemma toMero_mul {z₀ : ℂ} {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀) :
    toMero z₀ (fun z => g z * h z) = toMero z₀ g * toMero z₀ h := by
  simp only [toMero, dif_pos (hg.fun_mul hh), dif_pos hg, dif_pos hh, ← map_mul]; rfl
private lemma toMero_pow {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) :
    ∀ n : ℕ, toMero z₀ (fun z => g z ^ n) = toMero z₀ g ^ n
  | 0 => toMero_one z₀
  | n + 1 => by simp [pow_succ, toMero_mul (hg.fun_pow n) hg, toMero_pow hg n]
private lemma toMero_div {z₀ : ℂ} {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀)
    (hh0 : h z₀ ≠ 0) : toMero z₀ (fun z => g z / h z) = toMero z₀ g / toMero z₀ h := by
  rw [eq_div_iff (toMero_ne_zero_of_eval hh hh0), ← toMero_mul (hg.fun_div hh hh0) hh]
  exact toMero_congr ((hh.continuousAt.eventually_ne hh0).mono fun _ => div_mul_cancel₀ _)
private lemma toMero_sum {ι : Type*} (z₀ : ℂ) (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    toMero z₀ (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, toMero z₀ (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact toMero_zero z₀
  | cons a t h ih =>
    have hs : ∀ i ∈ t, AnalyticAt ℂ (f i) z₀ := fun _ m => hf _ (Finset.mem_cons_of_mem m)
    simp only [Finset.sum_cons h]; rw [toMero_add (hf a (t.mem_cons_self a))
      ((Finset.analyticAt_sum t hs).congr (Eventually.of_forall fun _ => Finset.sum_apply _ _ _)),
      ih hs]

/-- Differentiation on the holomorphic stalk `holGermSubring z₀`. -/
noncomputable def holDeriv (z₀ : ℂ) (x : holGermSubring z₀) : holGermSubring z₀ :=
  let g := x.2.choose
  let hg := x.2.choose_spec.1
  ⟨(deriv g : Filter.Germ (𝓝 z₀) ℂ), deriv g, hg.deriv, rfl⟩
private lemma holDeriv_spec {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) : holDeriv z₀ ⟨g, g, hg,
    rfl⟩ = ⟨deriv g, deriv g, hg.deriv, rfl⟩ :=
  Subtype.ext <| Germ.coe_eq.mpr
    (Germ.coe_eq.mp (⟨(g : Germ (𝓝 z₀) ℂ), g, hg, rfl⟩ : holGermSubring z₀).2.choose_spec.2).deriv
private lemma holDeriv_isFieldDeriv (z₀ : ℂ) : IsFieldDeriv (holDeriv z₀) := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨_, a, h₁, rfl⟩ ⟨_, b, h₂, rfl⟩ <;>
    have he := h₁.eventually_analyticAt.and h₂.eventually_analyticAt <;>
    [refine (holDeriv_spec (h₁.fun_add h₂)).trans ?_;
     refine (holDeriv_spec (h₁.fun_mul h₂)).trans ?_]
    <;> rw [holDeriv_spec h₁, holDeriv_spec h₂] <;> apply Subtype.ext ∘ Germ.coe_eq.mpr <;>
    [exact he.mono fun _ h => deriv_add h.1.differentiableAt h.2.differentiableAt;
     exact he.mono fun _ h => deriv_mul h.1.differentiableAt h.2.differentiableAt]

/-- Differentiation on the meromorphic stalk field `MeroGerm z₀`. -/
noncomputable def meroDeriv (z₀ : ℂ) (r : MeroGerm z₀) : MeroGerm z₀ :=
  let pair := (IsLocalization.mk'_surjective (nonZeroDivisors (holGermSubring z₀)) r).choose
  let ι := algebraMap (holGermSubring z₀) (MeroGerm z₀)
  (ι (holDeriv z₀ pair.1) * ι pair.2.1 - ι pair.1 * ι (holDeriv z₀ pair.2.1)) / (ι pair.2.1) ^ 2

/-- `meroDeriv z₀` is a field derivation on `MeroGerm z₀`. -/
lemma meroDeriv_isFieldDeriv (z₀ : ℂ) : IsFieldDeriv (meroDeriv z₀) :=
  fracDeriv_isFieldDeriv (holDeriv_isFieldDeriv z₀)
private lemma meroDeriv_toMero {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) : meroDeriv z₀ (toMero
    z₀ g) = toMero z₀ (deriv g) := by
  simp only [toMero, dif_pos hg, dif_pos hg.deriv]
  exact (fracDeriv_of (holDeriv_isFieldDeriv z₀) _).trans (congrArg _ (holDeriv_spec hg))
private lemma meroDeriv_toMero_of_hasDerivAt {z₀ : ℂ} {g g' : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (h :
    ∀ᶠ z in 𝓝 z₀, HasDerivAt g (g' z) z) : meroDeriv z₀ (toMero z₀ g) = toMero z₀ g' :=
  (meroDeriv_toMero hg).trans (toMero_congr (h.mono fun _ => HasDerivAt.deriv))
private lemma isPreconnected_punctured_ball (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected (Metric.ball p ε \ {p}) := by
  have hc : Convex ℝ {w : ℂ | w.re < 0} := fun a (ha : a.re < 0) b (hb : b.re < 0) s t hs ht h => by
    change (s • a + t • b).re < 0; simp only [add_re, smul_re, smul_eq_mul]
    rcases eq_or_lt_of_le hs with rfl | _; · simpa [show t = 1 by linarith] using hb
    nlinarith
  suffices (fun w => p + ε * exp w) '' {w : ℂ | w.re < 0} = Metric.ball p ε \ {p} from
    this ▸ hc.isPreconnected.image _ (by fun_prop)
  ext y; refine ⟨fun ⟨w, (hw : w.re < 0), e⟩ => e ▸ ⟨?_, by simp [hε.ne']⟩, fun h => ?_⟩
  · simpa [abs_of_pos hε, Complex.norm_exp] using
      mul_lt_of_lt_one_right hε (Real.exp_lt_one_iff.mpr hw)
  have hεc : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  have hu := div_ne_zero (sub_ne_zero.mpr h.2) hεc
  exact ⟨log ((y - p) / ε), show (log _).re < 0 from log_re _ ▸ Real.log_neg (norm_pos_iff.mpr hu)
    (by simpa [abs_of_pos hε, div_lt_one hε, dist_eq_norm] using h.1),
    by simp [exp_log hu, mul_div_cancel₀ _ hεc]⟩
private lemma isPreconnected_sdiff_isolated {U S : Set ℂ} (hUc : IsPreconnected U)
    (hiso : ∀ p ∈ U ∩ S, ∃ ε > 0, Metric.ball p ε ⊆ U ∧ Metric.ball p ε \ {p} ⊆ Sᶜ) :
    IsPreconnected (U \ S) := fun A B hAo hBo hsub hA hB => by
  classical
  open Metric in
  by_contra hno
  let ext (X : Set ℂ) := X ∪ {p ∈ U ∩ S | ∃ ε > 0, ball p ε \ {p} ⊆ (U \ S) ∩ X}
  have hext {X} (hX : IsOpen X) : IsOpen (ext X) := isOpen_iff_mem_nhds.mpr <| by
    rintro p (h | ⟨hp, ε, hε, hs⟩)
    · exact mem_of_superset (hX.mem_nhds h) fun _ => Or.inl
    · exact mem_of_superset (ball_mem_nhds p hε) fun w hw =>
        if e : w = p then e ▸ Or.inr ⟨hp, ε, hε, hs⟩ else Or.inl (hs ⟨hw, e⟩).2
  obtain ⟨w, hwU, hwA, hwB⟩ := hUc _ _ (hext hAo) (hext hBo) (fun p hp => if hS : p ∈ S then by
      obtain ⟨ε, hε, hU, hc⟩ := hiso p ⟨hp, hS⟩
      have hW : ball p ε \ {p} ⊆ U \ S := fun _ h => ⟨hU h.1, hc h⟩
      exact if mA : (_ ∩ A).Nonempty then Or.inl <| Or.inr ⟨⟨hp, hS⟩, ε, hε, fun q hq =>
        ⟨hW hq, (hsub (hW hq)).resolve_right fun hBq =>
          let ⟨z, hz, hAB⟩ := isPreconnected_punctured_ball p hε A B hAo hBo (hW.trans hsub) mA
            ⟨q, hq, hBq⟩; (hno ⟨z, hW hz, hAB⟩).elim⟩⟩
      else Or.inr <| Or.inr ⟨⟨hp, hS⟩, ε, hε, fun q hq =>
        ⟨hW hq, (hsub (hW hq)).resolve_left fun hAq => mA ⟨q, hq, hAq⟩⟩⟩
    else (hsub ⟨hp, hS⟩).imp Or.inl Or.inl)
    (let ⟨x, u, a⟩ := hA; ⟨x, u.1, Or.inl a⟩) (let ⟨x, u, b⟩ := hB; ⟨x, u.1, Or.inl b⟩)
  by_cases hwS : w ∈ S
  · obtain ⟨ε, hε, hU, hc⟩ := hiso w ⟨hwU, hwS⟩
    obtain ⟨q, ⟨⟨qA, qB⟩, qb⟩, qw⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {w}ᶜ) <|
      Filter.inter_mem (((hext hAo).inter (hext hBo)).mem_nhds ⟨hwA, hwB⟩)
        (ball_mem_nhds w hε)).and self_mem_nhdsWithin).exists
    exact hno ⟨q, ⟨hU qb, hc ⟨qb, qw⟩⟩, qA.resolve_right (hc ⟨qb, qw⟩ ·.1.2),
      qB.resolve_right (hc ⟨qb, qw⟩ ·.1.2)⟩
  · exact hno ⟨w, ⟨hwU, hwS⟩, hwA.resolve_right (hwS ·.1.2), hwB.resolve_right (hwS ·.1.2)⟩
private lemma isPreconnected_sdiff_finset {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U) (F :
    Finset ℂ) : IsPreconnected (U \ (F : Set ℂ)) :=
  isPreconnected_sdiff_isolated hUc fun p ⟨hpU, _⟩ => by
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp (hUo.sdiff (F.erase p).finite_toSet.isClosed) p
      ⟨hpU, by simp⟩
    exact ⟨ε, hε, fun _ hw => (hs hw).1, fun _ ⟨hw, hne⟩ hF =>
      (hs hw).2 (Finset.mem_erase.mpr ⟨hne, hF⟩)⟩

/-- Elements of `MeroGerm z₀` with zero `meroDeriv` are constant germs. -/
lemma meroDeriv_eq_zero_iff (z₀ : ℂ) (r : MeroGerm z₀) :
    meroDeriv z₀ r = 0 ↔ ∃ c : ℂ, r = toMero z₀ (fun _ => c) := by
  refine ⟨fun hr => ?_, fun ⟨c, e⟩ => by rw [e, meroDeriv_toMero_of_hasDerivAt analyticAt_const
    (Eventually.of_forall fun _ => hasDerivAt_const _ c), toMero_zero]⟩
  let G := holGermSubring z₀; let ι := algebraMap G (MeroGerm z₀)
  have hinj := IsFractionRing.injective G (MeroGerm z₀)
  obtain ⟨⟨A, B⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors G) r
  have hB0 := mem_nonZeroDivisors_iff_ne_zero.mp B.2
  have hιB : ι B.1 ≠ 0 := fun h => hB0 (hinj (h.trans (map_zero _).symm))
  dsimp only at hr ⊢; rw [IsFractionRing.mk'_eq_div] at hr ⊢
  rw [show meroDeriv z₀ (ι A / ι B.1) =
      (ι (holDeriv z₀ A) * ι B.1 - ι A * ι (holDeriv z₀ B.1)) / ι B.1 ^ 2
      from fracDeriv_div (holDeriv_isFieldDeriv z₀) A B.1 hB0,
    div_eq_zero_iff, ← map_mul, ← map_mul, ← map_sub] at hr
  have hnum := hinj ((hr.resolve_right (pow_ne_zero 2 hιB)).trans (map_zero _).symm)
  rcases A with ⟨_, a, ha, rfl⟩; rcases B with ⟨⟨_, b, hb, rfl⟩, _⟩
  rw [holDeriv_spec ha, holDeriv_spec hb] at hnum
  obtain ⟨δ, hδ, hb0⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (eventually_nhdsWithin_of_eventually_nhds (ha.eventually_analyticAt.and
      (hb.eventually_analyticAt.and (Germ.coe_eq.mp (congrArg Subtype.val hnum))))).and <|
      hb.eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (hB0 ∘ Subtype.ext ∘ Germ.coe_eq.mpr)
  open Metric in
  have hd {z} (hz : z ∈ ball z₀ δ \ {z₀}) : HasDerivAt (fun w => a w / b w) 0 z := by
    obtain ⟨⟨az, bz, hq : deriv a z * b z - a z * deriv b z = 0⟩, bn⟩ := hb0 hz.1 hz.2
    have h := az.differentiableAt.hasDerivAt.div bz.differentiableAt.hasDerivAt bn
    rwa [hq, zero_div] at h
  set z₁ := z₀ + (δ / 2 : ℝ)
  have hz₁ : z₁ ∈ ball z₀ δ \ {z₀} :=
    ⟨by simp [z₁, abs_of_pos hδ, half_lt_self hδ], by simp [z₁, hδ.ne']⟩
  let c := a z₁ / b z₁
  have hW : ∀ᶠ z in 𝓝[≠] z₀, a z = c * b z :=
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (ball_mem_nhds z₀ hδ))).mono fun _ ⟨n, m⟩ => (div_eq_iff (hb0 m n).2).mp <|
        (isOpen_ball.sdiff isClosed_singleton).is_const_of_deriv_eq_zero
          (isPreconnected_punctured_ball z₀ hδ)
          (fun _ h => (hd h).differentiableAt.differentiableWithinAt) (fun _ h => (hd h).deriv)
          ⟨m, n⟩ hz₁
  have heq : a =ᶠ[𝓝 z₀] fun z => c * b z := (eventually_nhdsWithin_iff.mp hW).mono fun z h =>
    if e : z = z₀ then e ▸ tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z₀)
      (ha.continuousAt.mono_left inf_le_left)
      ((continuousAt_const.mul hb.continuousAt).mono_left inf_le_left) hW else h e
  refine ⟨c, (div_eq_iff hιB).mpr ?_⟩
  simpa only [toMero, dif_pos ha, dif_pos hb] using
    (toMero_congr heq).trans (toMero_mul analyticAt_const hb)

/-- Rational germ subfield `ℂ(z) ≤ MeroGerm z₀`. -/
noncomputable def ratSubfield (z₀ : ℂ) : Subfield (MeroGerm z₀) :=
  Subfield.closure (Set.range (fun c : ℂ => toMero z₀ (fun _ => c)) ∪ {toMero z₀ (fun z => z)})
private lemma const_mem_ratSubfield (z₀ : ℂ) (c : ℂ) : toMero z₀ (fun _ => c) ∈ ratSubfield z₀ :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
private lemma id_mem_ratSubfield (z₀ : ℂ) : toMero z₀ (fun z => z) ∈ ratSubfield z₀ :=
  Subfield.subset_closure (Or.inr rfl)
private lemma ratSubfield_const (z₀ : ℂ) : ∀ r : MeroGerm z₀, meroDeriv z₀ r = 0 → r ∈ ratSubfield
    z₀ :=
  fun r hr => let ⟨c, e⟩ := (meroDeriv_eq_zero_iff z₀ r).mp hr; e ▸ const_mem_ratSubfield z₀ c

/-- `ratSubfield z₀` is closed under `meroDeriv z₀`. -/
lemma ratSubfield_isDiffSubfield (z₀ : ℂ) : IsDiffSubfield (meroDeriv z₀) (ratSubfield z₀) :=
  isDiffSubfield_closure (meroDeriv_isFieldDeriv z₀) <| by
    rintro _ (⟨c, rfl⟩ | rfl)
    · rw [(meroDeriv_eq_zero_iff z₀ _).mpr ⟨c, rfl⟩]; exact Subfield.zero_mem _
    · rw [meroDeriv_toMero_of_hasDerivAt (g := fun z => z) analyticAt_id
        (Eventually.of_forall hasDerivAt_id)]
      exact const_mem_ratSubfield z₀ 1
private lemma poly_mem_ratSubfield (z₀ : ℂ) (P : ℂ[X]) : toMero z₀ (fun z => eval z P) ∈ ratSubfield
    z₀ :=
  P.induction_on' (fun p q hp hq => by
    simpa only [eval_add, toMero_add (poly_analyticAt p z₀) (poly_analyticAt q z₀)] using
      (ratSubfield z₀).add_mem hp hq) fun n a => by
    have hid : AnalyticAt ℂ (fun z : ℂ => z) z₀ := analyticAt_id
    simp only [eval_monomial, toMero_mul analyticAt_const (hid.fun_pow n), toMero_pow hid]
    exact (ratSubfield z₀).mul_mem (const_mem_ratSubfield z₀ a)
      (pow_mem (id_mem_ratSubfield z₀) n)
private lemma toMero_poly_eq_zero_iff (z₀ : ℂ) (P : ℂ[X]) : toMero z₀ (fun z => eval z P) = 0 ↔ P =
    0 :=
  ⟨fun h => Polynomial.funext fun z => (eval_zero (x := z)).symm ▸
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun w _ => poly_analyticAt P w)
      isPreconnected_univ (mem_univ z₀) ((toMero_eq_zero_iff (poly_analyticAt P z₀)).mp h)
      (mem_univ z), fun h => by simp [h, toMero_zero]⟩
private lemma mem_ratSubfield_iff (z₀ : ℂ) (r : MeroGerm z₀) : r ∈ ratSubfield z₀ ↔ ∃ P Q : ℂ[X], Q
    ≠ 0 ∧ r = toMero z₀ (fun z => eval z P) / toMero z₀ (fun z => eval z Q) := by
  refine ⟨fun hr => ?_, fun ⟨P, Q, _, e⟩ =>
    e ▸ (ratSubfield z₀).div_mem (poly_mem_ratSubfield z₀ P) (poly_mem_ratSubfield z₀ Q)⟩
  let ev : ℂ[X] →+* MeroGerm z₀ := ⟨⟨⟨fun P => toMero z₀ (eval · P), by simpa using toMero_one z₀⟩,
    fun P Q => by simpa [eval_mul] using toMero_mul (poly_analyticAt P z₀) (poly_analyticAt Q z₀)⟩,
    by simpa using toMero_zero z₀,
    fun P Q => by simpa [eval_add] using toMero_add (poly_analyticAt P z₀) (poly_analyticAt Q z₀)⟩
  let φ : FractionRing ℂ[X] →+* MeroGerm z₀ := IsLocalization.lift fun y => Ne.isUnit
    fun h : ev y.1 = 0 => mem_nonZeroDivisors_iff_ne_zero.mp y.2
      ((toMero_poly_eq_zero_iff z₀ y.1).mp h)
  obtain ⟨q, rfl⟩ : r ∈ φ.fieldRange := Subfield.closure_le.mpr (by
    rintro _ (⟨c, rfl⟩ | rfl) <;> [exact ⟨algebraMap ℂ[X] _ (C c), by simp [φ, ev]⟩;
      exact ⟨algebraMap ℂ[X] _ X, by simp [φ, ev]⟩]) hr
  obtain ⟨⟨P, Q, hQ⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ℂ[X]) q
  exact ⟨P, Q, mem_nonZeroDivisors_iff_ne_zero.mp hQ, by simp [IsFractionRing.mk'_eq_div, φ, ev]⟩
private lemma meroDeriv_poly (z₀ : ℂ) (P : ℂ[X]) : meroDeriv z₀ (toMero z₀ (fun z => eval z P)) =
    toMero z₀ (fun z => eval z (derivative P)) :=
  meroDeriv_toMero_of_hasDerivAt (poly_analyticAt P z₀) (Eventually.of_forall P.hasDerivAt)

/-- Analytic germ at `z₀` lying in a Liouville tower over `ratSubfield z₀`. -/
def IsLiouvilleAt (g : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  AnalyticAt ℂ g z₀ ∧
    ∃ L : Subfield (MeroGerm z₀), IsElemTower (meroDeriv z₀) (ratSubfield z₀) L ∧ toMero z₀ g ∈ L

/-- Liouville-elementary germ at `0` via analytic continuation. -/
def IsLiouvilleElementary (g : ℂ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, h =ᶠ[𝓝 0] g ∧
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ h U ∧ ∃ z₁ ∈ U, IsLiouvilleAt h z₁
private lemma isLiouvilleAt_congr {g h : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀) (heq : g =ᶠ[𝓝 z₀]
    h) : IsLiouvilleAt h z₀ :=
  ⟨hg.1.congr heq, let ⟨L, hL, hm⟩ := hg.2; ⟨L, hL, toMero_congr heq ▸ hm⟩⟩
private lemma isLiouvilleAt_const (c : ℂ) (z₀ : ℂ) : IsLiouvilleAt (fun _ => c) z₀ :=
  ⟨analyticAt_const, _, .refl (ratSubfield_isDiffSubfield z₀), const_mem_ratSubfield z₀ c⟩
private lemma isLiouvilleAt_deriv {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀) : IsLiouvilleAt
    (deriv g) z₀ :=
  let ⟨ha, L, hL, hm⟩ := hg
  ⟨ha.deriv, L, hL, meroDeriv_toMero ha ▸
    (isElemTower_diffSubfield (meroDeriv_isFieldDeriv z₀) hL).2 _ hm⟩
private lemma tower_sup {z₀ : ℂ} {L₁ L₂ : Subfield (MeroGerm z₀)} (h₁ : IsElemTower (meroDeriv z₀)
    (ratSubfield z₀) L₁) (h₂ : IsElemTower (meroDeriv z₀) (ratSubfield z₀) L₂) : IsElemTower
    (meroDeriv z₀) (ratSubfield z₀) (L₁ ⊔ L₂) :=
  h₁.trans (isElemTower_sup_right (meroDeriv_isFieldDeriv z₀) (ratSubfield_const z₀)
    (isElemTower_le h₁) (isElemTower_diffSubfield (meroDeriv_isFieldDeriv z₀) h₁).2 h₂)
private lemma isLiouvilleAt_op {g h : ℂ → ℂ} {z₀ : ℂ} (o : ℂ → ℂ → ℂ) (hg : IsLiouvilleAt g z₀)
    (hh : IsLiouvilleAt h z₀) (ha : AnalyticAt ℂ (fun z => o (g z) (h z)) z₀)
    (hm : ∀ {L : Subfield (MeroGerm z₀)}, toMero z₀ g ∈ L → toMero z₀ h ∈ L →
      toMero z₀ (fun z => o (g z) (h z)) ∈ L) : IsLiouvilleAt (fun z => o (g z) (h z)) z₀ :=
  let ⟨_, L, t₁, m₁⟩ := hg; let ⟨_, _, t₂, m₂⟩ := hh
  ⟨ha, _, tower_sup t₁ t₂, hm (le_sup_left (a := L) m₁) (le_sup_right (a := L) m₂)⟩
private lemma isLiouvilleAt_add {g h : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀)
    (hh : IsLiouvilleAt h z₀) : IsLiouvilleAt (fun z => g z + h z) z₀ :=
  isLiouvilleAt_op _ hg hh (hg.1.add hh.1) fun a b => toMero_add hg.1 hh.1 ▸ add_mem a b
private lemma isLiouvilleAt_sub {g h : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀)
    (hh : IsLiouvilleAt h z₀) : IsLiouvilleAt (fun z => g z - h z) z₀ :=
  isLiouvilleAt_op _ hg hh (hg.1.sub hh.1) fun a b => toMero_sub hg.1 hh.1 ▸ sub_mem a b
private lemma isLiouvilleAt_mul {g h : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀)
    (hh : IsLiouvilleAt h z₀) : IsLiouvilleAt (fun z => g z * h z) z₀ :=
  isLiouvilleAt_op _ hg hh (hg.1.mul hh.1) fun a b => toMero_mul hg.1 hh.1 ▸ mul_mem a b
private lemma isLiouvilleAt_div {g h : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀)
    (hh : IsLiouvilleAt h z₀) (h0 : h z₀ ≠ 0) : IsLiouvilleAt (fun z => g z / h z) z₀ :=
  isLiouvilleAt_op _ hg hh (hg.1.div hh.1 h0) fun a b => toMero_div hg.1 hh.1 h0 ▸ div_mem a b
private lemma tower_ext {z : ℂ} {K : Subfield (MeroGerm z)} {θ : MeroGerm z} (t : IsElemTower
    (meroDeriv z) (ratSubfield z) K) (s : IsDiffSubfield (meroDeriv z) K → (∀ x ∈ Subfield.closure
    ((K : Set _) ∪ {θ}), meroDeriv z x = 0 → x ∈ K) → IsElemTower (meroDeriv z) K (Subfield.closure
    ((K : Set _) ∪ {θ}))) : IsElemTower (meroDeriv z) (ratSubfield z) (Subfield.closure ((K : Set _)
    ∪ {θ})) :=
  t.trans <| s (isElemTower_diffSubfield (meroDeriv_isFieldDeriv z) t).2
    fun _ _ h => isElemTower_le t (ratSubfield_const z _ h)
private lemma tower_ext_alg {z : ℂ} {K : Subfield (MeroGerm z)} {θ : MeroGerm z} (t : IsElemTower
    (meroDeriv z) (ratSubfield z) K) (h : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) : IsElemTower
    (meroDeriv z) (ratSubfield z) (Subfield.closure ((K : Set _) ∪ {θ})) :=
  tower_ext t fun d c => .step_alg d θ rfl
    (isDiffSubfield_of_alg (meroDeriv_isFieldDeriv z) d h) c h

/-- Every `IsElementaryAt` germ satisfies `IsLiouvilleAt`. -/
theorem isElementaryAt_isLiouvilleAt {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsElementaryAt g z₀) :
    IsLiouvilleAt g z₀ := by
  open Subfield in
  have hcp {f w₀} (hf : IsElementaryAt f w₀) : ∀ {u z}, u z = w₀ → IsLiouvilleAt u z →
      IsLiouvilleAt (fun w => f (u w)) z := by
    induction hf with
    | const c => exact fun _ _ => isLiouvilleAt_const c _
    | id => exact fun _ h => h
    | exp =>
      rintro u z _ ⟨ua, _, t, m⟩; have he := analyticAt_cexp.comp (f := u) ua
      have h0 := toMero_ne_zero_of_eval he (exp_ne_zero _)
      refine ⟨he, _, tower_ext t fun d c => .step_exp d _ _ rfl c m h0 ((div_eq_iff h0).mpr ?_),
        subset_closure (Or.inr rfl)⟩
      rw [meroDeriv_toMero ua, meroDeriv_toMero_of_hasDerivAt he (ua.eventually_analyticAt.mono
        fun _ h => h.differentiableAt.hasDerivAt.cexp), ← toMero_mul ua.deriv he]
      exact toMero_congr (Eventually.of_forall fun _ => mul_comm _ _)
    | @log _ hw =>
      rintro u z rfl ⟨ua, _, t, m⟩
      have hl := (analyticAt_clog hw).comp (f := u) ua; have h0 := slitPlane_ne_zero hw
      refine ⟨hl, _, tower_ext t fun d c => .step_log d _ _ rfl c m (toMero_ne_zero_of_eval ua h0)
        ?_, subset_closure (Or.inr rfl)⟩
      rw [meroDeriv_toMero ua, ← toMero_div ua.deriv ua h0]
      exact meroDeriv_toMero_of_hasDerivAt hl ((ua.eventually_analyticAt.and
        (ua.continuousAt (isOpen_slitPlane.mem_nhds hw))).mono
        fun _ h => h.1.differentiableAt.hasDerivAt.clog h.2)
    | add _ _ a b => exact fun e h => isLiouvilleAt_add (a e h) (b e h)
    | sub _ _ a b => exact fun e h => isLiouvilleAt_sub (a e h) (b e h)
    | mul _ _ a b => exact fun e h => isLiouvilleAt_mul (a e h) (b e h)
    | div _ _ h0 a b => exact fun e h => isLiouvilleAt_div (a e h) (b e h) (e.symm ▸ h0)
    | comp _ _ a b => exact fun e h => a (congrArg _ e) (b e h)
    | congr _ he ih => exact fun e h => isLiouvilleAt_congr (ih e h) (h.1.continuousAt (e ▸ he))
  exact hcp hg rfl ⟨analyticAt_id, _, .refl (ratSubfield_isDiffSubfield z₀), id_mem_ratSubfield z₀⟩

/-- Every `IsElementaryAnalytic` germ is `IsLiouvilleElementary`. -/
theorem isElementaryAnalytic_isLiouville {g : ℂ → ℂ} (hg : IsElementaryAnalytic g) :
    IsLiouvilleElementary g :=
  let ⟨h, he, U, ho, hc, h0, ha, z₁, hz, hl⟩ := hg
  ⟨h, he, U, ho, hc, h0, ha, z₁, hz, isElementaryAt_isLiouvilleAt hl⟩
private lemma exists_meroGerm_shift (z₁ : ℂ) : ∃ gm : MeroGerm z₁ → ∀ z, MeroGerm z, (∀ {a},
    AnalyticAt ℂ a z₁ → ∀ᶠ z in 𝓝[≠] z₁, gm (toMero z₁ a) z = toMero z a) ∧ (∀ x y, ∀ᶠ z in 𝓝[≠] z₁,
    gm (x + y) z = gm x z + gm y z) ∧ (∀ x y, ∀ᶠ z in 𝓝[≠] z₁, gm (x * y) z = gm x z * gm y z) ∧ (∀
    x, ∀ᶠ z in 𝓝[≠] z₁, gm (meroDeriv z₁ x) z = meroDeriv z (gm x z)) := by
  let G := holGermSubring z₁; let ι := algebraMap G (MeroGerm z₁)
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have ιNe {b} (hb : b ≠ 0) : ι b ≠ 0 := fun e => hb (hι (e.trans (map_zero ι).symm))
  let hTo (f : G) (z : ℂ) := toMero z f.2.choose; have hSp (f : G) := f.2.choose_spec
  have hEq {f : G} {a : ℂ → ℂ} (e : (a : Germ (𝓝 z₁) ℂ) = f.1) :
      ∀ᶠ z in 𝓝[≠] z₁, hTo f z = toMero z a :=
    (eventually_nhdsWithin_of_eventually_nhds
      (Germ.coe_eq.mp ((hSp f).2.trans e.symm)).eventually_nhds).mono fun _ => toMero_congr
  have hAn (f : G) : ∀ᶠ z in 𝓝[≠] z₁, AnalyticAt ℂ f.2.choose z :=
    eventually_nhdsWithin_of_eventually_nhds (hSp f).1.eventually_analyticAt
  have hNe {f : G} (hf : f ≠ 0) : ∀ᶠ z in 𝓝[≠] z₁, hTo f z ≠ 0 :=
    ((hAn f).and ((hSp f).1.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e =>
      hf (Subtype.ext ((hSp f).2.symm.trans (Germ.coe_eq.mpr e))))).mono
      fun _ h => toMero_ne_zero_of_eval h.1 h.2
  have hOp (c : ℂ → ℂ → ℂ) (m : ∀ z, MeroGerm z → MeroGerm z → MeroGerm z) (f g r : G)
      (hc : ((fun z => c (f.2.choose z) (g.2.choose z)) : Germ (𝓝 z₁) ℂ) = r.1)
      (hm : ∀ {z a b}, AnalyticAt ℂ a z → AnalyticAt ℂ b z →
        toMero z (fun w => c (a w) (b w)) = m z (toMero z a) (toMero z b)) :
      ∀ᶠ z in 𝓝[≠] z₁, hTo r z = m z (hTo f z) (hTo g z) :=
    ((hEq hc).and ((hAn f).and (hAn g))).mono fun _ ⟨e, a, b⟩ => e.trans (hm a b)
  have hAdd (f g) := hOp _ _ f g (f + g) (congrArg₂ (· + ·) (hSp f).2 (hSp g).2) toMero_add
  have hSub (f g) := hOp _ _ f g (f - g) (congrArg₂ (· - ·) (hSp f).2 (hSp g).2) toMero_sub
  have hMul (f g) := hOp _ _ f g (f * g) (congrArg₂ (· * ·) (hSp f).2 (hSp g).2) toMero_mul
  let rp (x : MeroGerm z₁) := (IsLocalization.mk'_surjective (nonZeroDivisors G) x).choose
  have rp0 (x) : (rp x).2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (rp x).2.2
  have rpE (x) : x = ι (rp x).1 / ι (rp x).2.1 :=
    (IsLocalization.mk'_surjective _ x).choose_spec.symm.trans (IsFractionRing.mk'_eq_div _)
  let gm (x : MeroGerm z₁) (z : ℂ) := hTo (rp x).1 z / hTo (rp x).2.1 z
  have gmQ (x a b) (hb : b ≠ 0) (hx : x = ι a / ι b) :
      ∀ᶠ z in 𝓝[≠] z₁, gm x z = hTo a z / hTo b z := by
    have hc := hι (by simpa only [← map_mul] using
      (div_eq_div_iff (ιNe (rp0 x)) (ιNe hb)).mp ((rpE x).symm.trans hx))
    filter_upwards [hMul (rp x).1 b, hMul a (rp x).2.1, hNe (rp0 x), hNe hb] with _ p q u v
    exact (div_eq_div_iff u v).mpr (by rw [← p, hc, q])
  refine ⟨gm, fun {a} ha => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · filter_upwards [gmQ (toMero z₁ a) ⟨a, a, ha, rfl⟩ 1 one_ne_zero
        (by simp only [toMero, dif_pos ha, map_one, div_one]; rfl),
      hEq (f := ⟨a, a, ha, rfl⟩) (a := a) rfl, hEq (f := 1) (a := fun _ => 1) rfl] with _ e p q
    rw [e, p, q, toMero_one, div_one]
  · set p := rp x; set q := rp y
    filter_upwards [gmQ (x + y) (p.1 * q.2.1 + p.2.1 * q.1) (p.2.1 * q.2.1)
      (mul_ne_zero (rp0 x) (rp0 y)) (by
        conv_lhs => rw [rpE x, rpE y]
        rw [div_add_div _ _ (ιNe (rp0 x)) (ιNe (rp0 y))]; simp only [map_add, map_mul, p, q]),
      hAdd _ _, hMul p.1 _, hMul _ q.1, hMul p.2.1 _, hNe (rp0 x), hNe (rp0 y)]
      with _ e a s t r u v; rw [e, a, s, t, r, ← div_add_div _ _ u v]
  · set p := rp x; set q := rp y
    filter_upwards [gmQ (x * y) (p.1 * q.1) (p.2.1 * q.2.1) (mul_ne_zero (rp0 x) (rp0 y)) (by
        conv_lhs => rw [rpE x, rpE y]
        rw [div_mul_div_comm, ← map_mul, ← map_mul]),
      hMul p.1 _, hMul p.2.1 _] with _ e s t; rw [e, s, t, div_mul_div_comm]
  · have hD (f) : ∀ᶠ z in 𝓝[≠] z₁, hTo (holDeriv z₁ f) z = meroDeriv z (hTo f z) :=
      ((hEq (f := holDeriv z₁ f) (a := deriv f.2.choose) rfl).and (hAn f)).mono
        fun _ h => h.1.trans (meroDeriv_toMero h.2).symm
    set a := (rp x).1; set b := (rp x).2.1
    filter_upwards [gmQ (meroDeriv z₁ x) (holDeriv z₁ a * b - a * holDeriv z₁ b) (b * b)
      (mul_ne_zero (rp0 x) (rp0 x)) (by
        conv_lhs => rw [rpE x]
        exact (show meroDeriv z₁ (ι a / ι b) =
            (ι (holDeriv z₁ a) * ι b - ι a * ι (holDeriv z₁ b)) / ι b ^ 2
            from fracDeriv_div (holDeriv_isFieldDeriv z₁) a b (rp0 x)).trans
          (by simp only [sq, map_sub, map_mul])), hSub _ _, hMul (holDeriv z₁ a) b,
      hMul a (holDeriv z₁ b), hMul b b, hD a, hD b] with _ e s p q r da db
    rw [e, s, p, q, r, da, db, ← sq, ← (meroDeriv_isFieldDeriv _).map_div]
private lemma meroGerm_shift_closure {z₁ : ℂ} {gm : MeroGerm z₁ → ∀ z, MeroGerm z}
    (h0 : ∀ᶠ z in 𝓝[≠] z₁, gm 0 z = 0) (h1 : ∀ᶠ z in 𝓝[≠] z₁, gm 1 z = 1)
    (hA : ∀ x y, ∀ᶠ z in 𝓝[≠] z₁, gm (x + y) z = gm x z + gm y z)
    (hM : ∀ x y, ∀ᶠ z in 𝓝[≠] z₁, gm (x * y) z = gm x z * gm y z)
    {s : Set (MeroGerm z₁)} {L : ∀ z, Subfield (MeroGerm z)}
    (hs : ∀ x ∈ s, ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ L z) :
    ∀ x ∈ Subfield.closure s, ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ L z :=
  Subfield.closure_le (t := {
    carrier := {x | ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ L z}
    zero_mem' := h0.mono fun _ e => e.symm ▸ (L _).zero_mem
    one_mem' := h1.mono fun _ e => e.symm ▸ (L _).one_mem
    add_mem' := fun a b => by
      filter_upwards [a, b, hA _ _] with _ a b e; exact e.symm ▸ (L _).add_mem a b
    mul_mem' := fun a b => by
      filter_upwards [a, b, hM _ _] with _ a b e; exact e.symm ▸ (L _).mul_mem a b
    neg_mem' := fun {x} a => by
      filter_upwards [a, hA x (-x), h0] with _ a e f
      exact eq_neg_of_add_eq_zero_right ((add_neg_cancel x ▸ e).symm.trans f) ▸ (L _).neg_mem a
    inv_mem' := fun {x} a => by
      by_cases hx : x = 0
      · rw [hx, inv_zero]; exact h0.mono fun _ e => e.symm ▸ (L _).zero_mem
      · filter_upwards [a, hM x⁻¹ x, h1] with _ a e f
        have h : gm x⁻¹ _ * gm x _ = 1 := (inv_mul_cancel₀ hx ▸ e).symm.trans f
        rw [(eq_div_iff (right_ne_zero_of_mul_eq_one h)).mpr h, one_div]
        exact (L _).inv_mem a }).mpr hs
private lemma isLiouvilleAt_eventually {h : ℂ → ℂ} {z₁ : ℂ} (hh : IsLiouvilleAt h z₁) :
    ∀ᶠ z in 𝓝 z₁, IsLiouvilleAt h z := by
  obtain ⟨gm, gmOf, gmAdd, gmMul, gmD⟩ := exists_meroGerm_shift z₁
  have h0 : ∀ᶠ z in 𝓝[≠] z₁, gm 0 z = 0 := by
    simpa only [toMero_zero] using gmOf (a := fun _ => 0) analyticAt_const
  have h1 : ∀ᶠ z in 𝓝[≠] z₁, gm 1 z = 1 := by
    simpa only [toMero_one] using gmOf (a := fun _ => 1) analyticAt_const
  have gmNe {x} (hx : x ≠ 0) : ∀ᶠ z in 𝓝[≠] z₁, gm x z ≠ 0 :=
    ((gmMul x x⁻¹).and h1).mono fun _ ⟨e, f⟩ h =>
      one_ne_zero (by rw [← f, ← mul_inv_cancel₀ hx, e, h, zero_mul])
  have gmDiv (x) {y} (hy : y ≠ 0) : ∀ᶠ z in 𝓝[≠] z₁, gm (x / y) z = gm x z / gm y z :=
    ((gmMul (x / y) y).and (gmNe hy)).mono fun _ ⟨m, n⟩ =>
      (eq_div_iff n).mpr (by rw [← m, div_mul_cancel₀ _ hy])
  open Subfield in
  let ok (K : Subfield (MeroGerm z₁)) := ∃ Kz : ∀ z, Subfield (MeroGerm z),
    (∀ᶠ z in 𝓝[≠] z₁, IsElemTower (meroDeriv z) (ratSubfield z) (Kz z)) ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ Kz z
  have hcl {K : Subfield (MeroGerm z₁)} (θ) {Kz : ∀ z, Subfield (MeroGerm z)}
      (hK : ∀ x ∈ K, ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ Kz z) :
      ∀ x ∈ Subfield.closure ((K : Set _) ∪ {θ}),
        ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ Subfield.closure ((Kz z : Set _) ∪ {gm θ z}) :=
    meroGerm_shift_closure h0 h1 gmAdd gmMul <| by
      rintro x (m | rfl)
      · exact (hK x m).mono fun _ h => subset_closure (Or.inl h)
      · exact Eventually.of_forall fun _ => subset_closure (Or.inr rfl)
  have hstep {K L} (ht : IsElemTower (meroDeriv z₁) K L) : ok K → ok L := by
    induction ht with
    | refl => exact id
    | trans _ _ h1 h2 => exact h2 ∘ h1
    | @step_alg K _ _ θ hL _ _ halg =>
      rintro ⟨Kz, hKz, hK⟩; subst hL; obtain ⟨P, hP0, hPev⟩ := halg
      have hpw (k) : ∀ᶠ z in 𝓝[≠] z₁, gm (θ ^ k) z = gm θ z ^ k :=
        Nat.rec (by simpa only [pow_zero] using h1) (fun k ih =>
          ((gmMul θ (θ ^ k)).and ih).mono fun _ ⟨e, i⟩ => by rw [pow_succ', e, i, pow_succ']) k
      have hEv (Q : K[X]) : ∀ᶠ z in 𝓝[≠] z₁, ∃ R : (Kz z)[X],
          (R.coeff P.natDegree).1 = gm (Q.coeff P.natDegree).1 z ∧
            eval₂ (Kz z).subtype (gm θ z) R = gm (eval₂ K.subtype θ Q) z :=
        Q.induction_on' (fun p q hp hq => by
          filter_upwards [hp, hq, gmAdd (p.coeff P.natDegree).1 (q.coeff P.natDegree).1,
            gmAdd (eval₂ K.subtype θ p) (eval₂ K.subtype θ q)] with _ ⟨a, ca, ea⟩ ⟨b, cb, eb⟩ c e
          exact ⟨a + b, by rw [coeff_add, coeff_add, Subfield.coe_add, Subfield.coe_add, ca, cb, c],
            by rw [eval₂_add, eval₂_add, ea, eb, e]⟩) fun k a => by
          filter_upwards [hK a.1 a.2, gmMul a.1 (θ ^ k), hpw k, h0] with _ m e w e0
          refine ⟨monomial k ⟨_, m⟩, ?_, by
            rw [eval₂_monomial, eval₂_monomial]; exact (e.trans (congrArg (gm a.1 _ * ·) w)).symm⟩
          rw [coeff_monomial, coeff_monomial]; split_ifs <;> [rfl; exact e0.symm]
      refine ⟨_, ?_, hcl θ hK⟩
      filter_upwards [hKz, hEv P, gmNe fun h => leadingCoeff_ne_zero.mpr hP0 (Subtype.ext h), h0]
        with z t ⟨R, rc, re⟩ hlc e0
      exact tower_ext_alg t ⟨R, fun e => hlc (by rw [leadingCoeff, ← rc, e, coeff_zero]; rfl),
        by rw [re, hPev, e0]⟩
    | step_log _ θ u hL _ hu hu0 hθ =>
      rintro ⟨Kz, hKz, hK⟩; subst hL; refine ⟨_, ?_, hcl θ hK⟩
      filter_upwards [hKz, hK u hu, gmNe hu0, gmD θ, gmD u, gmDiv (meroDeriv z₁ u) hu0]
        with z t m uz dθ du dv
      exact tower_ext t fun d c => .step_log d _ _ rfl c m uz (by rw [← dθ, hθ, dv, du])
    | step_exp _ θ u hL _ hu hθ0 hθ =>
      rintro ⟨Kz, hKz, hK⟩; subst hL; refine ⟨_, ?_, hcl θ hK⟩
      filter_upwards [hKz, hK u hu, gmNe hθ0, gmD θ, gmD u, gmDiv (meroDeriv z₁ θ) hθ0]
        with z t m θz dθ du dv
      exact tower_ext t fun d c => .step_exp d _ _ rfl c m θz (by rw [← du, ← hθ, dv, dθ])
  obtain ⟨hha, L, hL, hm⟩ := hh
  obtain ⟨Lz, hLz, hLm⟩ := hstep hL ⟨ratSubfield,
    Eventually.of_forall fun z => .refl (ratSubfield_isDiffSubfield z), fun x hx => by
      obtain ⟨P, Q, hQ, rfl⟩ := (mem_ratSubfield_iff z₁ x).mp hx
      filter_upwards [gmOf (poly_analyticAt P z₁), gmOf (poly_analyticAt Q z₁),
        gmDiv (toMero z₁ (eval · P)) ((toMero_poly_eq_zero_iff z₁ Q).not.mpr hQ)] with z p q e
      exact (mem_ratSubfield_iff z _).mpr ⟨P, Q, hQ, by rw [e, p, q]⟩⟩
  refine (eventually_nhdsWithin_iff.mp ?_).mono fun z hz =>
    if e : z = z₁ then e ▸ ⟨hha, L, hL, hm⟩ else hz e
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hha.eventually_analyticAt, hLz,
    hLm _ hm, gmOf hha] with z a t m e; exact ⟨a, Lz z, t, e ▸ m⟩
private lemma isLiouvilleElementary_avoid_finset {g : ℂ → ℂ} (hg : IsLiouvilleElementary g)
    (F : Finset ℂ) : ∃ h : ℂ → ℂ, h =ᶠ[𝓝 0] g ∧ ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
    (0 : ℂ) ∈ U ∧ AnalyticOnNhd ℂ h U ∧ ∃ z₂ ∈ U, z₂ ∉ F ∧ IsLiouvilleAt h z₂ := by
  rcases hg with ⟨h, he, U, ho, hc, h0, ha, z₁, hz, hL⟩
  obtain ⟨z, ⟨⟨zU, zL⟩, ze⟩, zn⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {z₁}ᶜ) <|
    inter_mem (inter_mem (ho.mem_nhds hz) (isLiouvilleAt_eventually hL))
      ((F.erase z₁).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))).and
      self_mem_nhdsWithin).exists
  exact ⟨h, he, U, ho, hc, h0, ha, z, zU, fun m => ze (Finset.mem_erase.mpr ⟨zn, m⟩), zL⟩
private lemma exists_analytic_primitive_at (z₀ : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) : ∃ G : ℂ →
    ℂ, AnalyticAt ℂ G z₀ ∧ G z₀ = 0 ∧ ∀ᶠ z in 𝓝 z₀, HasDerivAt G (g z) z := by
  open FormalMultilinearSeries Metric in
  obtain ⟨p, r, hp⟩ := hg
  obtain ⟨y, hy0, hylt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hp.r_pos.trans_le hp.r_le)
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hylt
  let q := ofScalars ℂ fun n => if n = 0 then 0 else p (n - 1) (fun _ => 1) / n
  have hqr : 0 < q.radius := hy0.trans_le <| q.le_radius_of_bound (C * y) fun n => by
    rw [ofScalars_norm]; rcases n with _ | n
    · simpa using mul_nonneg ((by positivity : (0 : ℝ) ≤ _).trans (hC 0)) y.2
    · have h1 : ‖p.coeff n‖ / (n + 1 : ℕ) ≤ ‖p n‖ := (div_le_self (norm_nonneg _)
        (by exact_mod_cast n.succ_pos)).trans (((p n).le_opNorm _).trans_eq (by simp))
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, norm_div,
        Complex.norm_natCast, pow_succ]
      calc ‖p.coeff n‖ / ↑(n + 1) * ((y : ℝ) ^ n * y) ≤ ‖p n‖ * y ^ n * y := by
            rw [← mul_assoc]; gcongr
        _ ≤ C * y := by gcongr; exact hC n
  have hmr := lt_min hp.r_pos hqr
  have hq : HasFPowerSeriesOnBall (fun z => q.sum (z - z₀)) q z₀ (min r q.radius) := by
    simpa using ((q.hasFPowerSeriesOnBall hqr).mono hmr (min_le_right _ _)).comp_sub z₀
  refine ⟨_, hq.analyticAt, by
      rw [sub_self, FormalMultilinearSeries.sum]
      exact (tsum_eq_single 0 fun n h => by
        cases n <;> [exact (h rfl).elim; simp [q]]).trans (by simp [q]),
    eventually_of_mem (eball_mem_nhds z₀ hmr) fun z hz => ?_⟩
  have hzw : z - z₀ ∈ eball 0 (min r q.radius) := by simpa [mem_eball, edist_eq_enorm_sub] using hz
  refine (hq.differentiableOn.differentiableAt (isOpen_eball.mem_nhds hz))
    |>.hasFDerivAt.hasDerivAt.congr_deriv ?_
  have htm (n) : (q.derivSeries n fun _ => z - z₀) 1 = p n fun _ => z - z₀ := by
    have hpr (s : Finset (Fin (1 + n))) (hs : s.card = n) :
        (q.changeOriginSeriesTerm 1 n s hs (fun _ => z - z₀)) (Fin.snoc 0 (1 : ℂ)) =
          (z - z₀) ^ n * (p.coeff n / (1 + n : ℕ)) := by
      rw [show (Fin.snoc 0 (1 : ℂ) : Fin 1 → ℂ) = fun _ => 1 from
        funext fun j => by rw [Fin.eq_zero j]; rfl, changeOriginSeriesTerm_apply]
      simp only [q, ofScalars, _root_.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
        List.prod_ofFn, Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, hs, one_pow,
        mul_one, add_eq_zero, one_ne_zero, false_and, ↓reduceIte, smul_eq_mul,
        FormalMultilinearSeries.coeff]
      rw [Nat.add_sub_cancel_left]; exact mul_comm ((p n 1) / (1 + n : ℕ)) _
    have h1n : ((1 + n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch : (Finset.univ : Finset {s : Finset (Fin (1 + n)) // s.card = n}).card = 1 + n :=
      (Finset.card_univ.trans (Fintype.card_of_subtype (Finset.univ.powersetCard n)
        fun _ => Finset.mem_powersetCard_univ)).trans <| (Finset.card_powersetCard n _).trans <| by
          rw [Finset.card_univ, Fintype.card_fin, add_comm 1 n]; exact n.choose_succ_self_right
    simp only [derivSeries, changeOriginSeries,
      ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, sum_apply, map_sum, FunLike.coe_sum,
      Finset.sum_apply, p.apply_eq_pow_smul_coeff, smul_eq_mul]
    exact (Finset.sum_congr rfl fun i _ =>
        (continuousMultilinearCurryFin1_apply _ (1 : ℂ)).trans (hpr i.1 i.2)).trans <| by
      rw [Finset.sum_const, hch, nsmul_eq_mul, ← mul_assoc,
        mul_comm ((1 + n : ℕ) : ℂ), mul_assoc, mul_div_cancel₀ _ h1n]
  simpa only [ContinuousLinearMap.apply_apply, add_sub_cancel] using
    ((hq.fderiv.hasSum hzw).map (ContinuousLinearMap.apply ℂ ℂ 1) (by fun_prop)).unique
      ((show HasSum (fun n => p n fun _ => z - z₀) (g z) by
        simpa using hp.hasSum (eball_subset_eball (min_le_left _ _) hzw)).congr_fun htm)
private lemma eventuallyEq_of_hasDerivAt_eq {g₁ g₂ g' : ℂ → ℂ} {z₀ : ℂ} (h0 : g₁ z₀ = g₂ z₀) (h₁ :
    ∀ᶠ z in 𝓝 z₀, HasDerivAt g₁ (g' z) z) (h₂ : ∀ᶠ z in 𝓝 z₀, HasDerivAt g₂ (g' z) z) : g₁ =ᶠ[𝓝 z₀]
    g₂ := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
  have hd {w} (hw : w ∈ Metric.ball z₀ r) : HasDerivAt (fun t => g₁ t - g₂ t) 0 w := by
    simpa using (hb hw).1.fun_sub (hb hw).2
  exact eventually_of_mem (Metric.ball_mem_nhds z₀ hr) fun z hz => sub_eq_zero.mp <|
    (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
      (fun _ h => (hd h).differentiableAt.differentiableWithinAt) (fun _ h => (hd h).deriv)
      hz (Metric.mem_ball_self hr)).trans (sub_eq_zero.mpr h0)

private lemma analyticAt_graph {f : ℂ × ℂ → ℂ} {g : ℂ → ℂ} (hf : AnalyticAt ℂ f (0, 0))
    (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) : AnalyticAt ℂ (fun t => f (t, g t)) 0 :=
  (congrArg ((0 : ℂ), ·) h0.symm ▸ hf).comp (f := fun t => (t, g t)) <|
    (((ContinuousLinearMap.inl ℂ ℂ ℂ).analyticAt 0).fun_add
      (((ContinuousLinearMap.inr ℂ ℂ ℂ).analyticAt _).comp hg)).congr (by simp)

/-- Every Picard iterate of an analytic germ is analytic and vanishes at `0`. -/
lemma picardSeq_analyticAt {f : ℂ × ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
    (hf : AnalyticAt ℂ f (0, 0)) (hφ : IsPicardSeq f φ) :
    ∀ k : ℕ, AnalyticAt ℂ (φ k) 0 ∧ φ k 0 = 0
  | 0 => ⟨analyticAt_const.congr hφ.1.symm, hφ.1.self_of_nhds⟩
  | k + 1 =>
    let ⟨ha, h0⟩ := picardSeq_analyticAt hf hφ k
    let ⟨_, ga, g0, gd⟩ := exists_analytic_primitive_at 0 (analyticAt_graph hf ha h0)
    ⟨ga.congr (eventuallyEq_of_hasDerivAt_eq (g0.trans (hφ.2 k).1.symm) gd (hφ.2 k).2), (hφ.2 k).1⟩

/-- Existence and germ uniqueness of holomorphic Picard sequences. -/
theorem exists_unique_picardSeq {f : ℂ × ℂ → ℂ} (hf : AnalyticAt ℂ f (0, 0)) :
    (∃ φ : ℕ → ℂ → ℂ, IsPicardSeq f φ ∧ ∀ k : ℕ, AnalyticAt ℂ (φ k) 0 ∧ φ k 0 = 0) ∧
    (∀ {f₂ : ℂ × ℂ → ℂ} {φ ψ : ℕ → ℂ → ℂ}, f =ᶠ[𝓝 (0, 0)] f₂ → IsPicardSeq f φ → IsPicardSeq f₂ ψ →
      ∀ k : ℕ, φ k =ᶠ[𝓝 0] ψ k) := by
  refine ⟨?_, fun {f₂ φ ψ} hff hφ hψ k => ?_⟩
  · have step (s : {g : ℂ → ℂ // AnalyticAt ℂ g 0 ∧ g 0 = 0}) :=
      exists_analytic_primitive_at 0 (analyticAt_graph hf s.2.1 s.2.2)
    let seq : ℕ → {g : ℂ → ℂ // AnalyticAt ℂ g 0 ∧ g 0 = 0} := Nat.rec
      ⟨fun _ => 0, analyticAt_const, rfl⟩ fun _ s =>
        ⟨(step s).choose, (step s).choose_spec.1, (step s).choose_spec.2.1⟩
    exact ⟨fun k => (seq k).1, ⟨.rfl, fun k => (step (seq k)).choose_spec.2⟩, fun k => (seq k).2⟩
  · induction k with
    | zero => exact hφ.1.trans hψ.1.symm
    | succ k ih =>
      obtain ⟨ha, h0⟩ := picardSeq_analyticAt hf hφ k
      have hp : Tendsto (fun t => (t, φ k t)) (𝓝 0) (𝓝 (0, 0)) :=
        congrArg ((0 : ℂ), ·) h0 ▸ continuousAt_id.prodMk ha.continuousAt
      exact eventuallyEq_of_hasDerivAt_eq ((hφ.2 k).1.trans (hψ.2 k).1.symm) (hφ.2 k).2
        ((hψ.2 k).2.mp ((ih.and (hp.eventually hff)).mono fun _ ⟨e, h⟩ d => by rwa [h, e]))

/-- Non-elementarity persists for all `m ≥ n` in rational-in-`y` Picard sequences. -/
theorem picard_nonelementary_irreversible {f : ℂ × ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
    {dP dQ : ℕ} {a : Fin dP → ℂ → ℂ} {b : Fin dQ → ℂ → ℂ}
    (hf : AnalyticAt ℂ f (0, 0))
    (ha : ∀ i, IsLiouvilleAt (a i) 0) (hb : ∀ j, IsLiouvilleAt (b j) 0)
    (hQ0 : (∑ j : Fin dQ, b j 0 * (0 : ℂ) ^ (j : ℕ)) ≠ 0)
    (hrat : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), f p * (∑ j : Fin dQ, b j p.1 * p.2 ^ (j : ℕ)) =
        ∑ i : Fin dP, a i p.1 * p.2 ^ (i : ℕ))
    (hφ : IsPicardSeq f φ) {n : ℕ} (hn : ¬ IsLiouvilleAt (φ n) 0) :
    ∀ m : ℕ, n ≤ m → ¬ IsLiouvilleAt (φ m) 0 ∧ ¬ IsElementaryAt (φ m) 0 := fun m hnm => by
  suffices hL : ¬ IsLiouvilleAt (φ m) 0 from ⟨hL, hL ∘ isElementaryAt_isLiouvilleAt⟩
  induction m, hnm using Nat.le_induction with
  | base => exact hn
  | succ k _ ih =>
    refine fun hk => ih ?_; rcases k with _ | j
    · exact isLiouvilleAt_congr (isLiouvilleAt_const 0 0) hφ.1.symm
    · open Finset in
      have hjoin {ι} (u : ι → ℂ → ℂ) (hu : ∀ i, IsLiouvilleAt (u i) 0) (s : Finset ι) :
          ∃ K, IsElemTower (meroDeriv 0) (ratSubfield 0) K ∧ ∀ i ∈ s, toMero 0 (u i) ∈ K :=
        s.cons_induction ⟨_, .refl (ratSubfield_isDiffSubfield 0), by simp⟩ fun i _ _ ⟨K₁, t₁, m⟩ =>
          let ⟨_, K₂, t₂, m₂⟩ := hu i; ⟨K₁ ⊔ K₂, tower_sup t₁ t₂, fun l hl =>
            (mem_cons.mp hl).elim (· ▸ le_sup_right (a := K₁) m₂) (le_sup_left (a := K₁) <| m l ·)⟩
      let N := max dP dQ
      let cf {d} (c : Fin d → ℂ → ℂ) (m : ℕ) (t : ℂ) := if h : m < d then c ⟨m, h⟩ t else 0
      have hrg {d} (hd : d ≤ N) (c : Fin d → ℂ → ℂ) (p : ℂ × ℂ) :
          ∑ i, c i p.1 * p.2 ^ (i : ℕ) = ∑ m ∈ Finset.range N, cf c m p.1 * p.2 ^ m :=
        (sum_congr rfl fun i _ => by simp [cf, i.2]).trans <|
          (Fin.sum_univ_eq_sum_range (fun m => cf c m p.1 * p.2 ^ m) d).trans <|
            sum_subset (range_mono hd) fun _ _ h => by simp [cf, mt Finset.mem_range.mpr h]
      have hcfL {d} {c : Fin d → ℂ → ℂ} (hc : ∀ i, IsLiouvilleAt (c i) 0) (m) :
          IsLiouvilleAt (cf c m) 0 := by
        dsimp [cf]; split_ifs <;> [exact hc _; exact isLiouvilleAt_const 0 0]
      let g := deriv (φ (j + 2)); have hgL := isLiouvilleAt_deriv hk
      obtain ⟨K, hK, hmK⟩ := hjoin (Sum.elim (Sum.elim (fun i : Fin N => cf a i)
        fun i : Fin N => cf b i) fun _ : Unit => g)
        (Sum.rec (Sum.rec (fun i => hcfL ha i) fun i => hcfL hb i) fun _ => hgL) .univ
      let mkP {d} (c : Fin d → ℂ → ℂ) (hc : ∀ i : Fin N, toMero 0 (cf c i) ∈ K) : K[X] :=
        ∑ i : Fin N, monomial i ⟨toMero 0 (cf c i), hc i⟩
      have haK (i : Fin N) : toMero 0 (cf a i) ∈ K := hmK (.inl (.inl i)) (by simp)
      have hbK (i : Fin N) : toMero 0 (cf b i) ∈ K := hmK (.inl (.inr i)) (by simp)
      let H := mkP a haK - C ⟨toMero 0 g, hmK (.inr ()) (by simp)⟩ * mkP b hbK
      have hpr (l) : Tendsto (fun t => (t, φ l t)) (𝓝 0) (𝓝 (0, 0)) :=
        let ⟨hl, h0⟩ := picardSeq_analyticAt hf hφ l
        congrArg ((0 : ℂ), ·) h0 ▸ continuousAt_id.prodMk hl.continuousAt
      have hka := (picardSeq_analyticAt hf hφ (j + 1)).1
      have hAn {d} (c : Fin d → ℂ → ℂ) (hc : ∀ i, IsLiouvilleAt (c i) 0) :
          AnalyticAt ℂ (fun t => ∑ i, c i t * φ (j + 1) t ^ (i : ℕ)) 0 :=
        (analyticAt_sum .univ fun i _ => (hc i).1.fun_mul (hka.fun_pow (i : ℕ))).congr
          (Eventually.of_forall fun _ => sum_apply _ _ _)
      have hEv {d} (hd : d ≤ N) (c : Fin d → ℂ → ℂ) (hc : ∀ i, IsLiouvilleAt (c i) 0) (m) :
          eval₂ K.subtype (toMero 0 (φ (j + 1))) (mkP c m) =
            toMero 0 fun t => ∑ i, c i t * φ (j + 1) t ^ (i : ℕ) := by
        simp only [mkP, eval₂_finsetSum, eval₂_monomial, fun t => hrg hd c (t, φ (j + 1) t),
          ← Fin.sum_univ_eq_sum_range _ N,
          toMero_sum 0 _ _ fun (i : Fin N) _ => (hcfL hc i).1.fun_mul (hka.fun_pow _)]
        exact sum_congr rfl fun i _ => by
          rw [toMero_mul (hcfL hc i).1 (hka.fun_pow _), toMero_pow hka]; rfl
      have hHev : eval₂ K.subtype (toMero 0 (φ (j + 1))) H = 0 := by
        rw [eval₂_sub, eval₂_mul, eval₂_C, hEv (le_max_left _ _) a ha, hEv (le_max_right _ _) b hb]
        change _ - toMero 0 g * _ = 0
        rw [← toMero_mul hgL.1 (hAn b hb), ← toMero_sub (hAn a ha) (hgL.1.fun_mul (hAn b hb)),
          toMero_eq_zero_iff ((hAn a ha).fun_sub (hgL.1.fun_mul (hAn b hb)))]
        exact ((hφ.2 (j + 1)).2.and ((hpr (j + 1)).eventually hrat)).mono
          fun _ ⟨d, r⟩ => by simp [d.deriv, r]
      by_cases hH0 : H ≠ 0
      · exact ⟨hka, _, tower_ext_alg hK ⟨H, hH0, hHev⟩, Subfield.subset_closure (Or.inr rfl)⟩
      · push Not at hH0
        have hfin : ∀ᶠ t in 𝓝 0, ∀ i : Fin N, cf a i t = g t * cf b i t :=
          eventually_all.mpr fun i => by
            have hc := congrArg (fun R : K[X] => (R.coeff i).1) hH0
            simp only [H, mkP, coeff_sub, coeff_C_mul, coeff_zero, ZeroMemClass.coe_zero,
              Subfield.coe_sub, Subfield.coe_mul, finsetSum_coeff, coeff_monomial, Fin.val_inj,
              sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
            change toMero 0 (cf a i) - toMero 0 g * toMero 0 (cf b i) = 0 at hc
            rw [← toMero_mul hgL.1 (hcfL hb i).1,
              ← toMero_sub (hcfL ha i).1 (hgL.1.fun_mul (hcfL hb i).1),
              toMero_eq_zero_iff ((hcfL ha i).1.fun_sub (hgL.1.fun_mul (hcfL hb i).1))] at hc
            exact hc.mono fun _ => sub_eq_zero.mp
        have hQc : ContinuousAt (fun p : ℂ × ℂ => ∑ i, b i p.1 * p.2 ^ (i : ℕ)) (0, 0) :=
          tendsto_finsetSum _ fun i _ => ((hb i).1.continuousAt.comp
            (f := Prod.fst) continuousAt_fst).mul (continuousAt_snd.pow _)
        have hfg : ∀ᶠ p in 𝓝 ((0 : ℂ), 0), f p = g p.1 :=
          (hrat.and ((hQc.eventually_ne hQ0).and (continuousAt_fst hfin))).mono fun p ⟨r, q, c⟩ =>
            mul_right_cancel₀ q <| r.trans <| by
              simp_rw [hrg (le_max_left _ _) a, hrg (le_max_right _ _) b,
                ← Fin.sum_univ_eq_sum_range _ N, mul_sum]
              exact sum_congr rfl fun i _ => by rw [c i, mul_assoc]
        exact isLiouvilleAt_congr hk <| eventuallyEq_of_hasDerivAt_eq
          ((hφ.2 (j + 1)).1.trans (hφ.2 j).1.symm)
          (((hφ.2 (j + 1)).2.and ((hpr (j + 1)).eventually hfg)).mono fun _ ⟨d, e⟩ => e ▸ d)
          (((hφ.2 j).2.and ((hpr j).eventually hfg)).mono fun _ ⟨d, e⟩ => e ▸ d)

/-- Non-Liouville-elementarity persists in non-degenerate linear Picard sequences. -/
lemma picard_linear_nonelementary_irreversible {a b : ℂ → ℂ} {F : Finset ℂ}
    (h0F : (0 : ℂ) ∉ F)
    (ha : ∀ z : ℂ, z ∉ F → IsLiouvilleAt a z)
    (hb : ∀ z : ℂ, z ∉ F → IsLiouvilleAt b z)
    (hb_ne : ∃ z₀ : ℂ, z₀ ∉ F ∧ b z₀ ≠ 0)
    {φ : ℕ → ℂ → ℂ} (hφ : IsPicardSeq (fun p => a p.1 + b p.1 * p.2) φ)
    {n : ℕ} (hn : ¬ IsLiouvilleElementary (φ n)) :
    ∀ m : ℕ, n ≤ m → ¬ IsLiouvilleElementary (φ m) := fun m hnm => by
  induction m, hnm using Nat.le_induction with
  | base => exact hn
  | succ k _ ih =>
    refine fun hk1 => ih ?_
    rcases k with _ | k
    · exact isElementaryAnalytic_isLiouville
        (((IsElementaryAt.const 0 0).congr hφ.1.symm).isElementaryAnalytic)
    · have hFc : IsPreconnected (F : Set ℂ)ᶜ := by
        simpa [compl_eq_univ_sdiff] using isPreconnected_sdiff_finset isOpen_univ
          isPreconnected_univ F
      have hbev {z} (hz : z ∉ F) : ∀ᶠ w in 𝓝[≠] z, b w ≠ 0 :=
        (hb z hz).1.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 =>
          let ⟨z₀, hz₀, hn0⟩ := hb_ne
          hn0 <| AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (fun w hw => (hb w hw).1) hFc hz h0 hz₀
      have hka := (picardSeq_analyticAt (((ha 0 h0F).1.comp (f := Prod.fst) analyticAt_fst).fun_add
        (((hb 0 h0F).1.comp (f := Prod.fst) analyticAt_fst).fun_mul analyticAt_snd)) hφ (k + 1)).1
      obtain ⟨h, hheq, U, hUo, hUc, h0U, hhan, z₁, hz₁U, hz₁F, hz₁L⟩ :=
        isLiouvilleElementary_avoid_finset hk1 F
      have hUF := hUo.sdiff F.finite_toSet.isClosed; let W := (U \ (F : Set ℂ)) \ {z | b z = 0}
      have hWo : IsOpen W := isOpen_iff_mem_nhds.mpr fun z h =>
        inter_mem (hUF.mem_nhds h.1) ((hb z h.1.2).1.continuousAt.eventually_ne h.2)
      have hWc := isPreconnected_sdiff_isolated (isPreconnected_sdiff_finset hUo hUc F) fun p hp =>
        let ⟨ε, hε, s⟩ := Metric.eventually_nhds_iff.mp (inter_mem (hUF.mem_nhds hp.1)
          (eventually_nhdsWithin_iff.mp (hbev hp.1.2)))
        ⟨ε, hε, fun _ w => (s w).1, fun _ w => (s w.1).2 w.2⟩
      obtain ⟨z₂, ⟨hz₂, hz₂L⟩, hbz₂⟩ := ((eventually_nhdsWithin_of_eventually_nhds
        (inter_mem (hUF.mem_nhds ⟨hz₁U, hz₁F⟩) (isLiouvilleAt_eventually hz₁L))).and
        (hbev hz₁F)).exists
      open Metric in
      obtain ⟨r₀, hr₀, hb0⟩ := Metric.eventually_nhds_iff.mp <| inter_mem (hUF.mem_nhds ⟨h0U, h0F⟩)
        <| hka.eventually_analyticAt.and <| (hheq.deriv.and (hφ.2 (k + 1)).2).mono fun t ⟨d, p⟩ =>
          show deriv h t - a t = φ (k + 1) t * b t by rw [d, p.deriv]; ring
      obtain ⟨w, wb, bw⟩ := ((eventually_nhdsWithin_of_eventually_nhds
        (ball_mem_nhds 0 hr₀)).and (hbev h0F)).exists
      classical
      let gk (z) := if z ∈ ball (0 : ℂ) r₀ then φ (k + 1) z else (deriv h z - a z) / b z
      have hgk {z} (hz : z ∈ W) : (deriv h z - a z) / b z = gk z := by
        dsimp [gk]; split_ifs with m <;> [exact (div_eq_iff hz.2).mpr (hb0 m).2.2; rfl]
      refine ⟨gk, eventually_of_mem (ball_mem_nhds 0 hr₀) fun _ h => if_pos h, ball 0 r₀ ∪ W,
        isOpen_ball.union hWo, (convex_ball 0 r₀).isPreconnected.union' ⟨w, wb, (hb0 wb).1, bw⟩ hWc,
        Or.inl (mem_ball_self hr₀), by
          rintro z (m | m)
          · exact (hb0 m).2.1.congr (eventually_of_mem (isOpen_ball.mem_nhds m)
              fun _ n => (if_pos n).symm)
          · exact (((hhan.deriv z m.1.1).sub (ha z m.1.2).1).div (hb z m.1.2).1 m.2).congr
              (eventually_of_mem (hWo.mem_nhds m) fun _ => hgk),
        z₂, Or.inr ⟨hz₂, hbz₂⟩, isLiouvilleAt_congr (isLiouvilleAt_div (isLiouvilleAt_sub
          (isLiouvilleAt_deriv hz₂L) (ha z₂ hz₂.2)) (hb z₂ hz₂.2) hbz₂)
          (eventually_of_mem (hWo.mem_nhds ⟨hz₂, hbz₂⟩) fun _ => hgk)⟩
private lemma aexp {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) :
    AnalyticAt ℂ (fun z => exp (g z)) z₀ := analyticAt_cexp.comp hg
private lemma IsElementaryAt.cexp {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsElementaryAt g z₀) :
    IsElementaryAt (fun z => Complex.exp (g z)) z₀ := (IsElementaryAt.exp (g z₀)).comp hg
private lemma IsElementaryAt.cmul {g : ℂ → ℂ} {z₀ : ℂ} (c : ℂ) (hg : IsElementaryAt g z₀) :
    IsElementaryAt (fun z => c * g z) z₀ := (IsElementaryAt.const c z₀).mul hg
private lemma IsElementaryAt.exp_mul (β z₀ : ℂ) :
    IsElementaryAt (fun z => Complex.exp (β * z)) z₀ := ((IsElementaryAt.id z₀).cmul β).cexp
private lemma IsElementary2At.cexp {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} (hf : IsElementary2At f p₀) :
    IsElementary2At (fun p => exp (f p)) p₀ := .comp₁ (.exp (f p₀)) hf
private lemma toMero_inv {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hg0 : g z₀ ≠ 0) :
    toMero z₀ (fun z => (g z)⁻¹) = (toMero z₀ g)⁻¹ := by
  simpa only [one_div, toMero_one] using toMero_div (g := fun _ => 1) analyticAt_const hg hg0
private noncomputable def evalMero (z₀ : ℂ) : ℂ[X] →+* MeroGerm z₀ where
  toFun P := toMero z₀ (fun z => eval z P)
  map_one' := by simpa only [eval_one] using toMero_one z₀
  map_mul' P Q := by
    simpa only [eval_mul] using toMero_mul (poly_analyticAt P z₀) (poly_analyticAt Q z₀)
  map_zero' := by simpa only [eval_zero] using toMero_zero z₀
  map_add' P Q := by
    simpa only [eval_add] using toMero_add (poly_analyticAt P z₀) (poly_analyticAt Q z₀)
private noncomputable def constMero (z₀ : ℂ) : ℂ →+* MeroGerm z₀ := (evalMero z₀).comp C
private lemma constMero_eq (z₀ : ℂ) (c : ℂ) : constMero z₀ c = toMero z₀ (fun _ => c) := by
  change toMero z₀ (fun z => eval z (C c)) = _; simp only [eval_C]
private lemma constMero_mem (z₀ : ℂ) (c : ℂ) : constMero z₀ c ∈ ratSubfield z₀ :=
  (constMero_eq z₀ c).symm ▸ const_mem_ratSubfield z₀ c
private lemma constMero_ne {z₀ : ℂ} {c : ℂ} (hc : c ≠ 0) : constMero z₀ c ≠ 0 :=
  (map_ne_zero (constMero z₀)).mpr hc
private lemma toMero_natCast (z₀ : ℂ) (n : ℕ) :
    (n : MeroGerm z₀) = toMero z₀ (fun _ => (n : ℂ)) := by rw [← constMero_eq, map_natCast]
private lemma toMero_cmul {z₀ : ℂ} (c : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) :
    toMero z₀ (fun z => c * g z) = constMero z₀ c * toMero z₀ g := by
  simpa only [constMero_eq] using toMero_mul (g := fun _ => c) analyticAt_const hg
private lemma toMero_poly_ne_zero (z₀ : ℂ) {P : ℂ[X]} (hP : P ≠ 0) :
    toMero z₀ (fun z => eval z P) ≠ 0 := mt (toMero_poly_eq_zero_iff z₀ P).mp hP
private lemma poly_toMero_injective (z₀ : ℂ) {P Q : ℂ[X]}
    (h : toMero z₀ (fun z => eval z P) = toMero z₀ (fun z => eval z Q)) : P = Q :=
  sub_eq_zero.mp <| (toMero_poly_eq_zero_iff z₀ (P - Q)).mp <| by
    simpa only [eval_sub, toMero_sub (poly_analyticAt P z₀) (poly_analyticAt Q z₀), sub_eq_zero]
      using h
open Finset in
private lemma isLiouvilleAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {z₀ : ℂ}
    (hf : ∀ i ∈ s, IsLiouvilleAt (f i) z₀) : IsLiouvilleAt (fun z => ∑ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLiouvilleAt_const 0 z₀
  | insert a s ha ih =>
    exact isLiouvilleAt_congr (isLiouvilleAt_add (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi)))
      (Eventually.of_forall fun z => (sum_insert (f := fun i => f i z) ha).symm)
private lemma isLiouvilleAt_isLiouvilleElementary {g : ℂ → ℂ} (hg : IsLiouvilleAt g 0) :
    IsLiouvilleElementary g :=
  let ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hg.1.eventually_analyticAt
  ⟨g, .rfl, Metric.ball 0 r, Metric.isOpen_ball, (convex_ball 0 r).isPreconnected,
    Metric.mem_ball_self hr, fun _ hz => hb hz, 0, Metric.mem_ball_self hr, hg⟩
private noncomputable def adjSub {Ω : Type*} [Field Ω] (K : Subfield Ω) (θ : Ω) : Subfield Ω :=
  Subfield.closure ((K : Set Ω) ∪ {θ})
private lemma adjSub_le {Ω : Type*} [Field Ω] {K : Subfield Ω} {θ : Ω} : K ≤ adjSub K θ :=
  fun _ hx => Subfield.subset_closure (.inl hx)
private lemma mem_adjSub {Ω : Type*} [Field Ω] {K : Subfield Ω} {θ : Ω} : θ ∈ adjSub K θ :=
  Subfield.subset_closure (.inr rfl)
private lemma hasLiouvilleForm_of_equiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    {D₁ : F₁ → F₁} {D₂ : F₂ → F₂} (e : F₁ ≃+* F₂)
    (hcomm : ∀ x : F₁, D₂ (e x) = e (D₁ x)) {r : F₁}
    (h : HasLiouvilleForm D₂ (e r)) : HasLiouvilleForm D₁ r := by
  rcases h with ⟨v, m, c, u, hc, hu, heq⟩
  refine ⟨e.symm v, m, fun i => e.symm (c i), fun i => e.symm (u i),
    fun i => e.injective (by rw [← hcomm, e.apply_symm_apply, hc i, map_zero]),
    fun i h0 => hu i (by simpa using congrArg e h0), e.injective ?_⟩
  simp only [heq, map_add, map_sum, map_mul, map_div₀, ← hcomm, e.apply_symm_apply]
private lemma adjSub_hconst_gen {Ω : Type*} [Field Ω] {D : Ω → Ω} (hD : IsFieldDeriv D)
    {K : Subfield Ω} (hcK : ∀ x : Ω, D x = 0 → x ∈ K) (hK : IsDiffSubfield D K)
    {θ : Ω} (dx : K[X]) (e : FractionRing K[X] ≃+* adjSub K θ)
    (heP : ∀ P : K[X], (e (algebraMap K[X] (FractionRing K[X]) P)).1 = eval₂ K.subtype θ P)
    (heD : ∀ r : FractionRing K[X],
      D (e r).1 =
        (e (ratFuncDeriv (fun x : K => ⟨D x.1, hK x.1 x.2⟩) (hD.restrict hK) dx r)).1) :
    ∀ r : FractionRing K[X],
      ratFuncDeriv (fun x : K => ⟨D x.1, hK x.1 x.2⟩) (hD.restrict hK) dx r = 0 →
      ∃ c : K, r = algebraMap K[X] (FractionRing K[X]) (C c) := fun r hr =>
  ⟨⟨(e r).1, hcK _ (by rw [heD, hr, map_zero, ZeroMemClass.coe_zero])⟩,
    e.injective (Subtype.ext (by rw [heP, eval₂_C]; rfl))⟩
private def ExpStep {Ω : Type*} [Field Ω] (D : Ω → Ω) (K : Subfield Ω) (θ du : Ω) : Prop :=
  IsFieldDeriv D ∧ (∀ x, D x = 0 → x ∈ K) ∧ IsDiffSubfield D K ∧ du ∈ K ∧ D θ = du * θ ∧
    ∀ P : K[X], eval₂ K.subtype θ P = 0 → P = 0
private lemma ExpStep.ne_zero {Ω : Type*} [Field Ω] {D : Ω → Ω} {K θ du} (h : ExpStep D K θ du) :
    θ ≠ 0 := fun h0 => X_ne_zero (h.2.2.2.2.2 X (by rw [eval₂_X, h0]))
private lemma ExpStep.diff {Ω : Type*} [Field Ω] {D : Ω → Ω} {K θ du} (h : ExpStep D K θ du) :
    IsDiffSubfield D (adjSub K θ) := isDiffSubfield_closure h.1 <| by
  rintro x (hx | rfl); · exact adjSub_le (h.2.2.1 x hx)
  exact h.2.2.2.2.1 ▸ mul_mem (adjSub_le h.2.2.2.1) mem_adjSub
private lemma ExpStep.setup {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K θ du}
    (h : ExpStep D K θ du) :
    let dx : K[X] := C ⟨du, h.2.2.2.1⟩ * X; let alg := algebraMap K[X] (FractionRing K[X])
    let rD := ratFuncDeriv (fun x : K => ⟨D x.1, h.2.2.1 x.1 x.2⟩) (h.1.restrict h.2.2.1) dx
    alg X ≠ 0 ∧ ∃ e : FractionRing K[X] ≃+* adjSub K θ,
      (∀ P N {y}, eval₂ K.subtype θ P = y * θ ^ N → (e (alg P / alg X ^ N)).1 = y) ∧
      (∀ r, D (e r).1 = (e (rD r)).1) ∧ ∀ r, rD r = 0 → ∃ c : K, r = alg (C c) := by
  obtain ⟨e, heP, heD⟩ := ratFunc_equiv_of_trans h.1 h.2.2.1 h.2.2.2.2.2 (C ⟨du, h.2.2.2.1⟩ * X)
    (by rw [eval₂_mul, eval₂_C, eval₂_X]; exact h.2.2.2.2.1)
  have hdv (P N) {y} (hy : eval₂ K.subtype θ P = y * θ ^ N) :
      (e (algebraMap K[X] _ P / algebraMap K[X] _ X ^ N)).1 = y := by
    rw [map_div₀, map_pow, Subfield.coe_div, SubmonoidClass.coe_pow, heP, heP, eval₂_X, hy,
      mul_div_cancel_right₀ _ (pow_ne_zero N h.ne_zero)]
  exact ⟨fun hx => X_ne_zero (IsFractionRing.injective K[X] (FractionRing K[X])
    (hx.trans (map_zero _).symm)), e, hdv, heD, adjSub_hconst_gen h.1 h.2.1 h.2.2.1 _ e heP heD⟩
open Finset in
private lemma laurent_repr {Ω : Type*} [Field Ω] {K : Subfield Ω} {θ : Ω} (hθ0 : θ ≠ 0)
    {ι : Type*} (s : Finset ι) (k : ℤ) {a : Ω} (ha : a ∈ K) (b : ι → Ω) (hb : ∀ i ∈ s, b i ∈ K)
    (ev : ι → ℤ) (hev : ∀ i ∈ s, ev i ≠ k) : ∃ (P : K[X]) (N d : ℕ), (d : ℤ) - N = k ∧
      P.coeff d = ⟨a, ha⟩ ∧
      eval₂ K.subtype θ P = (a * θ ^ k + ∑ i ∈ s, b i * θ ^ ev i) * θ ^ N := by
  classical
  let N : ℕ := (-k).toNat + s.sup fun i => (-ev i).toNat
  have heN (i) (hi : i ∈ s) : 0 ≤ ev i + N := by
    have := le_sup (f := fun j => (-ev j).toNat) hi; omega
  have hzp (m : ℤ) (hm : 0 ≤ m + N) : θ ^ (m + N).toNat = θ ^ m * θ ^ N := by
    rw [← zpow_natCast θ N, ← zpow_add₀ hθ0, ← zpow_natCast, Int.toNat_of_nonneg hm]
  let bk (i : ι) : K := if hi : i ∈ s then ⟨b i, hb i hi⟩ else 0
  refine ⟨C ⟨a, ha⟩ * X ^ (k + N).toNat + ∑ i ∈ s, C (bk i) * X ^ (ev i + N).toNat, N,
    (k + N).toNat, by omega, ?_, ?_⟩
  · simp only [coeff_add, coeff_C_mul_X_pow, ite_true, finsetSum_coeff]
    rw [sum_eq_zero fun i hi => if_neg (by have := hev i hi; have := heN i hi; omega), add_zero]
  · simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, eval₂_finsetSum,
      Subfield.coe_subtype, add_mul, sum_mul, mul_assoc, hzp k (by omega)]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => by simp [bk, hi, hzp _ (heN i hi)])
private lemma ExpStep.ode_poly {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K θ du}
    (h : ExpStep D K θ du) {u : Ω} (vA vB : Ω) (hu : u ∈ adjSub K θ) (PA PB : K[X]) (NA NB : ℕ)
    (hA : eval₂ K.subtype θ PA = vA * θ ^ NA) (hB : eval₂ K.subtype θ PB = vB * θ ^ NB)
    (hode : D u + vA * u = vB) : let duK : K := ⟨du, h.2.2.2.1⟩
    ∃ (Q : K[X]) (M : ℕ), (u ≠ 0 → Q ≠ 0) ∧
      ((polyDeriv _ (h.1.restrict h.2.2.1) (C duK * X) Q - C ((M : K) * duK) * Q) * X ^ NA +
        PA * Q) * X ^ NB = PB * X ^ (M + NA) := by
  have hDK := h.1.restrict h.2.2.1; let duK : K := ⟨du, h.2.2.2.1⟩
  let alg := algebraMap K[X] (FractionRing K[X])
  obtain ⟨halgX, e, hediv, heD, hconst⟩ := h.setup; let U := e.symm ⟨u, hu⟩
  have hF : ratFuncDeriv _ hDK (C duK * X) U + alg PA / alg X ^ NA * U = alg PB / alg X ^ NB :=
    e.injective <| Subtype.ext <| by rw [map_add, map_mul, Subfield.coe_add, Subfield.coe_mul,
      ← heD, e.apply_symm_apply, hediv PA NA hA, hediv PB NB hB, hode]
  obtain ⟨Q, M, hUQ⟩ := laurent_of_exp_linear_ode hDK duK hconst PA PB NA NB hF
  refine ⟨Q, M, fun hu0 h0 => hu0 (by simpa [U, h0] using congrArg (fun x => (e x).1) hUQ), ?_⟩
  rw [hUQ, exp_laurent_deriv_poly, div_mul_div_comm, ← pow_add,
    div_add_div _ _ (pow_ne_zero M halgX) (pow_ne_zero (NA + M) halgX),
    div_eq_div_iff (mul_ne_zero (pow_ne_zero M halgX) (pow_ne_zero (NA + M) halgX))
      (pow_ne_zero NB halgX)] at hF
  simp only [alg, ← map_pow, ← map_mul, ← map_add] at hF
  exact mul_right_cancel₀ (pow_ne_zero M (X_ne_zero : (X : K[X]) ≠ 0))
    (by linear_combination IsFractionRing.injective K[X] (FractionRing K[X]) hF)
private lemma ExpStep.risch_coeff {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K θ du}
    (h : ExpStep D K θ du) {ι : Type*} (s : Finset ι) {k : ℤ} (hk : k ≠ 0) {a : Ω} (ha : a ∈ K)
    (b : ι → Ω) (hb : ∀ i ∈ s, b i ∈ K) (ev : ι → ℤ) (hev : ∀ i ∈ s, ev i ≠ k) {g : Ω}
    (hgL : g ∈ adjSub K θ) (hgeq : g = a * θ ^ k + ∑ i ∈ s, b i * θ ^ ev i)
    (hLF : HasLiouvilleForm (fun x : adjSub K θ => ⟨D x.1, h.diff x.1 x.2⟩) ⟨g, hgL⟩) :
    ∃ q ∈ K, a = D q + (k : Ω) * du * q := by
  obtain ⟨halgX, e, hediv, heD, hconst⟩ := h.setup
  obtain ⟨P, N, d, _, hPc, hPe⟩ := laurent_repr h.ne_zero s k ha b hb ev hev
  have hel : e (algebraMap K[X] _ P / algebraMap K[X] _ X ^ N) = ⟨g, hgL⟩ :=
    Subtype.ext (hediv P N (hgeq ▸ hPe))
  obtain ⟨Q, M, _, _, _, _, _, _, _, heq⟩ := exp_trans_laurent_liouville (h.1.restrict h.2.2.1)
    ⟨du, h.2.2.2.1⟩ hconst P N (hasLiouvilleForm_of_equiv e (fun r => Subtype.ext (heD r))
      (hel.symm ▸ hLF))
  rw [exp_laurent_deriv_poly, div_add' _ _ _ (pow_ne_zero M halgX), div_eq_div_iff
    (pow_ne_zero N halgX) (pow_ne_zero M halgX), ← map_pow, ← map_pow, ← map_mul, ← map_mul,
    ← map_add, ← map_mul] at heq
  have hp := IsFractionRing.injective K[X] (FractionRing K[X]) heq
  have hc := congrArg (fun R : K[X] => (R.coeff (d + M)).1) hp
  rw [coeff_mul_X_pow, hPc, add_mul, mul_assoc, ← pow_add, coeff_add, coeff_C_mul_X_pow,
    if_neg (by omega), add_zero, coeff_mul_X_pow'] at hc
  by_cases hge : N ≤ d + M
  · rw [if_pos hge, coeff_exp_laurent_num, show ((d + M - N : ℕ) : ℤ) - M = k by omega,
      Subfield.coe_add, Subfield.coe_mul, Subfield.coe_mul,
      show ((k : K) : Ω) = k from map_intCast K.subtype k] at hc
    exact ⟨_, (Q.coeff (d + M - N)).2, hc⟩
  · exact ⟨0, K.zero_mem, by simpa [if_neg hge, h.1.map_zero] using hc⟩
private lemma ExpStep.logDeriv {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K θ du}
    (h : ExpStep D K θ du) {v s : Ω} (hv : v ∈ adjSub K θ) (hv0 : v ≠ 0) (hs : s ∈ K)
    (heq : D v / v = s) : ∃ (m : ℤ) (w : Ω), w ∈ K ∧ w ≠ 0 ∧ s = D w / w + (m : Ω) * du := by
  obtain ⟨Q, M, hQ, hp⟩ := h.ode_poly (-s) 0 hv (C ⟨-s, neg_mem hs⟩) 0 0 0 (by simp) (by simp)
    (by linear_combination (div_eq_iff hv0).mp heq)
  let m : ℤ := Q.natDegree - M
  have hcd := congrArg (fun R : K[X] => (R.coeff Q.natDegree).1) hp
  simp only [pow_zero, mul_one, zero_mul, coeff_add, coeff_exp_laurent_num, coeff_C_mul, coeff_zero,
    Subfield.coe_add, Subfield.coe_mul, ZeroMemClass.coe_zero] at hcd
  rw [show ((m : K) : Ω) = m from map_intCast K.subtype m] at hcd
  have hw0 : (Q.coeff Q.natDegree).1 ≠ 0 :=
    fun z => leadingCoeff_ne_zero.mpr (hQ hv0) (Subtype.ext z)
  exact ⟨m, _, (Q.coeff Q.natDegree).2, hw0, by
    rw [eq_comm, div_add' _ _ _ hw0, div_eq_iff hw0]; linear_combination hcd⟩
private lemma ExpStep.zero_mode {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K θ du}
    (h : ExpStep D K θ du) {ι : Type*} (s : Finset ι) {S a₀ : Ω} (hS : S ∈ K) (ha₀ : a₀ ∈ K)
    (b : ι → Ω) (hb : ∀ i ∈ s, b i ∈ K) (ev : ι → ℤ) (hev : ∀ i ∈ s, ev i ≠ 0) {q : Ω}
    (hq : q ∈ adjSub K θ) (hode : D q + S * q = a₀ + ∑ i ∈ s, b i * θ ^ ev i) :
    ∃ q₀ ∈ K, D q₀ + S * q₀ = a₀ := by
  obtain ⟨PB, NB, d, _, hPBc, hPBe⟩ := laurent_repr h.ne_zero s 0 ha₀ b hb ev hev
  obtain rfl : d = NB := by omega
  obtain ⟨Q, M, _, hp⟩ := h.ode_poly S _ hq (C ⟨S, hS⟩) PB 0 d (by simp) (by simpa using hPBe) hode
  have hc := congrArg (fun R : K[X] => (R.coeff (M + d)).1) hp
  rw [pow_zero, mul_one, add_zero, coeff_mul_X_pow, coeff_add, coeff_exp_laurent_num, sub_self,
    Int.cast_zero, zero_mul, zero_mul, add_zero, coeff_C_mul, add_comm M d, coeff_mul_X_pow,
    hPBc] at hc
  exact ⟨(Q.coeff M).1, (Q.coeff M).2, hc⟩
private lemma ExpStep.no_laurent {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K Θ du}
    (h : ExpStep D K Θ du) {bp bn : Ω} (hbp : bp ∈ K) (hbn : bn ∈ K) (hbp0 : bp ≠ 0) {q : ℕ}
    (hq : 1 ≤ q) :
    ¬ ∃ w ∈ adjSub K Θ, w ≠ 0 ∧ D w / w = bp * Θ ^ (q : ℤ) + bn * Θ ^ (-(q : ℤ)) := by
  rintro ⟨w, hw, hw0, hweq⟩
  obtain ⟨Q, M, hQ, hp⟩ := h.ode_poly (-(bp * Θ ^ (q : ℤ) + bn * Θ ^ (-(q : ℤ)))) 0 hw
    (C (-⟨bp, hbp⟩) * X ^ (2 * q) + C (-⟨bn, hbn⟩)) 0 q 0
    (by simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Subfield.coe_subtype,
          Subfield.coe_neg, zpow_neg, zpow_natCast, two_mul, pow_add]
        linear_combination bn * inv_mul_cancel₀ (pow_ne_zero q h.ne_zero)) (by simp)
    (by linear_combination (div_eq_iff hw0).mp hweq)
  have hc := congrArg (·.coeff (Q.natDegree + 2 * q)) hp
  rw [pow_zero, mul_one, zero_mul, coeff_add, coeff_mul_X_pow', if_pos (by omega),
    coeff_exp_laurent_num, coeff_eq_zero_of_natDegree_lt (by omega),
    (h.1.restrict h.2.2.1).map_zero, mul_zero, add_zero, zero_add, add_mul, coeff_add,
    mul_right_comm _ _ Q, coeff_mul_X_pow, coeff_C_mul, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (show Q.natDegree < Q.natDegree + 2 * q by omega), mul_zero,
    add_zero, coeff_zero] at hc
  exact mul_ne_zero (neg_ne_zero.mpr fun z => hbp0 (congrArg Subtype.val z))
    (leadingCoeff_ne_zero.mpr (hQ hw0)) hc
private lemma ExpStep.dichotomy {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K Θ du}
    (h : ExpStep D K Θ du) {bp bn a : Ω} (hbp : bp ∈ K) (hbn : bn ∈ K) (ha : a ∈ K) (hbp0 : bp ≠ 0)
    (ha0 : a ≠ 0) {q : ℕ} (hq : 1 ≤ q) (p : ℤ) {u : Ω} (hu : u ∈ adjSub K Θ)
    (hode : D u + (bp * Θ ^ (q : ℤ) + bn * Θ ^ (-(q : ℤ))) * u = a * Θ ^ p) :
    bn = 0 ∧ ((∃ s : ℤ, s ≠ 0 ∧ ∃ w ∈ K, w ≠ 0 ∧ D w / w = (s : Ω) * du) ∨
      ∃ m : ℕ, 1 ≤ m ∧ p = (m : ℤ) * q) := by
  have hDK := h.1.restrict h.2.2.1; let duK : K := ⟨du, h.2.2.2.1⟩
  let Np := (-p).toNat; let dp := (p + Np).toNat; let bpK : K := ⟨bp, hbp⟩; let bnK : K := ⟨bn, hbn⟩
  have hbpK0 : bpK ≠ 0 := fun z => hbp0 (congrArg Subtype.val z)
  obtain ⟨Q, M, hQ, hp0⟩ := h.ode_poly _ _ hu (C bpK * X ^ (2 * q) + C bnK) (C ⟨a, ha⟩ * X ^ dp) q
    Np (by simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Subfield.coe_subtype,
             zpow_neg, zpow_natCast, two_mul, pow_add, add_mul, mul_assoc,
             inv_mul_cancel₀ (pow_ne_zero q h.ne_zero), mul_one]; rfl)
    (by simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Subfield.coe_subtype, mul_assoc]
        rw [← zpow_natCast Θ Np, ← zpow_add₀ h.ne_zero, ← zpow_natCast,
          Int.toNat_of_nonneg (by omega)]) hode
  have hQ0 : Q ≠ 0 := hQ fun z => mul_ne_zero ha0 (zpow_ne_zero p h.ne_zero)
    (by simpa [z, h.1.map_zero] using hode.symm)
  let Dq := polyDeriv _ hDK (C duK * X) Q - C ((M : K) * duK) * Q
  have hcf (k : ℕ) : (if q ≤ k then Dq.coeff (k - q) else 0) +
      (if 2 * q ≤ k then bpK * Q.coeff (k - 2 * q) else 0) + bnK * Q.coeff k =
      if k + Np = dp + M + q then ⟨a, ha⟩ else 0 := by
    have hp : Dq * X ^ (q + Np) + C bpK * Q * X ^ (2 * q + Np) + C bnK * Q * X ^ Np =
      C ⟨a, ha⟩ * X ^ (dp + M + q) := by linear_combination hp0
    have hc := congrArg (·.coeff (k + Np)) hp; rw [coeff_C_mul_X_pow] at hc
    simpa only [coeff_add, coeff_mul_X_pow', coeff_C_mul, Nat.add_le_add_iff_right,
      Nat.le_add_left, ite_true, Nat.add_sub_cancel_right, Nat.add_sub_add_right] using hc
  have hDq0 {k} (hk : Q.coeff k = 0) : Dq.coeff k = 0 := by
    rw [coeff_exp_laurent_num, hk, hDK.map_zero, mul_zero, add_zero]
  have hiz {P : Prop} [Decidable P] {x : K} (hx : P → x = 0) : (if P then x else 0) = 0 := by
    split_ifs with hp; exacts [hx hp, rfl]
  let dM := Q.natDegree; let dm := Q.natTrailingDegree
  have hdm : Q.coeff dm ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hQ0
  have hlt0 {k} (hk : k < dm) : Q.coeff k = 0 := coeff_eq_zero_of_lt_natTrailingDegree hk
  have hle : dm ≤ dM := natTrailingDegree_le_natDegree Q
  have htop : dM + 2 * q + Np = dp + M + q := by
    by_contra hne; have hc := hcf (dM + 2 * q)
    rw [if_pos (by omega), hDq0 (coeff_eq_zero_of_natDegree_lt (by omega)), zero_add,
      if_pos (by omega), Nat.add_sub_cancel,
      coeff_eq_zero_of_natDegree_lt (show dM < dM + 2 * q by omega), mul_zero, add_zero,
      if_neg hne] at hc; exact mul_ne_zero hbpK0 (leadingCoeff_ne_zero.mpr hQ0) hc
  have hbn0 : bn = 0 := by
    by_contra hne; have hc := hcf dm
    rw [hiz fun _ => hDq0 (hlt0 (by omega)), hiz fun _ => mul_eq_zero_of_right _ (hlt0 (by omega)),
      zero_add, zero_add, if_neg (by omega)] at hc
    exact mul_ne_zero (fun z => hne (congrArg Subtype.val z)) hdm hc
  refine ⟨hbn0, ?_⟩; have hbnK : bnK = 0 := Subtype.ext hbn0
  by_cases hdM : dm = M
  · by_cases hdvd : (q : ℤ) ∣ p
    · have hpq : (q : ℤ) ≤ p := by omega
      obtain ⟨m₀, rfl⟩ := hdvd; have : 1 ≤ m₀ := by nlinarith
      exact .inr ⟨m₀.toNat, by omega, by rw [mul_comm, Int.toNat_of_nonneg (by omega)]⟩
    · have hall (j : ℕ) : Q.coeff (M + j * q) ≠ 0 := by
        induction j with
        | zero => simpa [hdM] using hdm
        | succ j ih =>
          intro hz; have hc := hcf (M + j * q + 2 * q)
          have hne : M + j * q + 2 * q + Np ≠ dp + M + q := fun he => hdvd ⟨j + 1, by
            have := congrArg (Nat.cast (R := ℤ)) he; push_cast at this
            linarith [show (dp : ℤ) - Np = p by omega]⟩
          rw [if_pos (by omega), show M + j * q + 2 * q - q = M + (j + 1) * q by
              rw [add_mul, one_mul]; omega, hDq0 hz, zero_add, if_pos (by omega),
            Nat.add_sub_cancel, hbnK, zero_mul, add_zero, if_neg hne] at hc
          exact mul_ne_zero hbpK0 ih hc
      exact (hall (dM + 1) (coeff_eq_zero_of_natDegree_lt (by nlinarith))).elim
  · let s : ℤ := (dm : ℤ) - M; have hc := congrArg Subtype.val (hcf (dm + q))
    rw [if_pos (by omega), Nat.add_sub_cancel, coeff_exp_laurent_num, hiz fun _ =>
      mul_eq_zero_of_right _ (hlt0 (by omega)), hbnK, zero_mul, add_zero, add_zero,
      if_neg (by omega), Subfield.coe_add, Subfield.coe_mul, Subfield.coe_mul,
      ZeroMemClass.coe_zero, show ((s : K) : Ω) = s from map_intCast K.subtype s] at hc
    have hw0 : (Q.coeff dm).1 ≠ 0 := fun z => hdm (Subtype.ext z)
    exact .inl ⟨-s, by omega, _, (Q.coeff dm).2, hw0,
      (div_eq_iff hw0).mpr (by rw [Int.cast_neg]; linear_combination hc)⟩
private def MStep (z₀ : ℂ) (K : Subfield (MeroGerm z₀)) (θ du : MeroGerm z₀) : Prop :=
  ratSubfield z₀ ≤ K ∧ ExpStep (meroDeriv z₀) K θ du
private lemma MStep.le {z₀ K θ du} (h : MStep z₀ K θ du) : ratSubfield z₀ ≤ adjSub K θ :=
  h.1.trans adjSub_le
private lemma MStep.mk' {z₀ K θ du} (h0K : ratSubfield z₀ ≤ K)
    (hK : IsDiffSubfield (meroDeriv z₀) K) (hdu : du ∈ K) (hθ0 : θ ≠ 0)
    (hθ : meroDeriv z₀ θ = du * θ)
    (hno : ∀ n : ℕ, 1 ≤ n → ¬ ∃ y ∈ K, y ≠ 0 ∧ meroDeriv z₀ y / y = (n : MeroGerm z₀) * du) :
    MStep z₀ K θ du :=
  ⟨h0K, meroDeriv_isFieldDeriv z₀, fun x hx => h0K (ratSubfield_const z₀ x hx), hK, hdu, hθ,
    exp_transcendental_of_no_logDeriv (meroDeriv_isFieldDeriv z₀) hK hdu hθ0 hθ hno⟩
private lemma MStep.laurent {z₀ K Θ₁ du₁} (h : MStep z₀ K Θ₁ du₁) {Θ₂ bp bn : MeroGerm z₀}
    (hΘ₂0 : Θ₂ ≠ 0) (hbp : bp ∈ K) (hbn : bn ∈ K) (hbp0 : bp ≠ 0) {q : ℕ} (hq : 1 ≤ q)
    (hd : meroDeriv z₀ Θ₂ = (bp * Θ₁ ^ (q : ℤ) + bn * Θ₁ ^ (-(q : ℤ))) * Θ₂) :
    MStep z₀ (adjSub K Θ₁) Θ₂ (bp * Θ₁ ^ (q : ℤ) + bn * Θ₁ ^ (-(q : ℤ))) :=
  .mk' h.le h.2.diff (add_mem (mul_mem (adjSub_le hbp) (zpow_mem mem_adjSub _))
    (mul_mem (adjSub_le hbn) (zpow_mem mem_adjSub _))) hΘ₂0 hd fun n hn ⟨y, hy, hy0, hly⟩ =>
    h.2.no_laurent (mul_mem (natCast_mem _ n) hbp) (mul_mem (natCast_mem _ n) hbn)
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hbp0) hq
      ⟨y, hy, hy0, by linear_combination hly⟩
private lemma MStep.mono {z₀ K Θ₁ du₁} (h : MStep z₀ K Θ₁ du₁) {Θ₂ bp : MeroGerm z₀}
    (hΘ₂0 : Θ₂ ≠ 0) (hbp : bp ∈ K) (hbp0 : bp ≠ 0) (hd : meroDeriv z₀ Θ₂ = bp * Θ₁ * Θ₂) :
    MStep z₀ (adjSub K Θ₁) Θ₂ (bp * Θ₁) := by
  simpa using h.laurent hΘ₂0 hbp (zero_mem _) hbp0 (q := 1) le_rfl (by simpa using hd)
private lemma rat_no_logDeriv_poly (z₀ : ℂ) {S : ℂ[X]} (hS : S ≠ 0) :
    ¬ ∃ r ∈ ratSubfield z₀, r ≠ 0 ∧ meroDeriv z₀ r / r = toMero z₀ (fun z => eval z S) := by
  rintro ⟨r, hr, hr0, heq⟩; obtain ⟨P, Q, hQ0, rfl⟩ := (mem_ratSubfield_iff z₀ r).mp hr
  have hP0 : P ≠ 0 := fun h => hr0 (by simp [h, toMero_zero])
  have hpQ := toMero_poly_ne_zero z₀ hQ0; have hmul := (div_eq_iff hr0).mp heq
  rw [(meroDeriv_isFieldDeriv z₀).map_div, meroDeriv_poly, meroDeriv_poly, mul_div_assoc',
    div_eq_div_iff (pow_ne_zero 2 hpQ) hpQ] at hmul
  have pM (A : ℂ[X]) : toMero z₀ (fun z => eval z A) = evalMero z₀ A := rfl
  simp only [pM, ← map_pow, ← map_mul, ← map_sub] at hmul
  have hp2 : derivative P * Q - P * derivative Q = S * P * Q :=
    mul_right_cancel₀ hQ0 (by linear_combination poly_toMero_injective z₀ hmul)
  have hbd {A B : ℂ[X]} (h : derivative A * B ≠ 0) :
      (derivative A * B).natDegree < A.natDegree + B.natDegree :=
    (natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)).trans_lt <|
      Nat.add_lt_add_right (natDegree_derivative_lt fun z =>
        h (by simp [derivative_eq_zero.mpr z])) _
  have hlt : (derivative P * Q - P * derivative Q).natDegree < P.natDegree + Q.natDegree := by
    by_cases h1 : derivative P * Q = 0 <;> by_cases h2 : derivative Q * P = 0
    · exact (mul_ne_zero (mul_ne_zero hS hP0) hQ0
        (by rw [← hp2, h1, mul_comm P, h2, sub_zero])).elim
    · simpa [h1, mul_comm P, add_comm] using hbd h2
    · simpa [mul_comm P, h2] using hbd h1
    · exact (natDegree_sub_le _ _).trans_lt
        (max_lt (hbd h1) (by simpa [mul_comm P, add_comm] using hbd h2))
  rw [hp2, natDegree_mul (mul_ne_zero hS hP0) hQ0, natDegree_mul hS hP0] at hlt; omega
private lemma rat_risch_poly_ode (z₀ : ℂ) {S A : ℂ[X]} (hS : 1 ≤ S.natDegree) {r : MeroGerm z₀}
    (hr : r ∈ ratSubfield z₀)
    (hode : meroDeriv z₀ r + toMero z₀ (fun z => eval z S) * r = toMero z₀ (fun z => eval z A)) :
    ∃ R : ℂ[X], derivative R + S * R = A ∧ (R ≠ 0 → A.natDegree = R.natDegree + S.natDegree) := by
  obtain ⟨P₀, Q₀, hQ₀0, rfl⟩ := (mem_ratSubfield_iff z₀ r).mp hr
  let g := EuclideanDomain.gcd P₀ Q₀
  have hg0 : g ≠ 0 := fun h => hQ₀0 (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  obtain ⟨⟨P, hP⟩, Q, hQ⟩ := (⟨EuclideanDomain.gcd_dvd_left P₀ Q₀,
    EuclideanDomain.gcd_dvd_right P₀ Q₀⟩ : (g ∣ P₀) ∧ (g ∣ Q₀))
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hQ₀0)
  have hcop : IsCoprime Q P := EuclideanDomain.gcd_isUnit_iff.mp <|
    let ⟨v, hv⟩ := EuclideanDomain.dvd_gcd
      (hP ▸ mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_right Q P))
      (hQ ▸ mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_left Q P))
    .of_mul_eq_one v (mul_left_cancel₀ hg0 (by linear_combination hv.symm))
  have pM (T) : toMero z₀ (fun z => eval z T) = evalMero z₀ T := rfl
  have hpQ := toMero_poly_ne_zero z₀ hQ0; have hgM : evalMero z₀ g ≠ 0 := toMero_poly_ne_zero z₀ hg0
  rw [show toMero z₀ (fun z => eval z P₀) / toMero z₀ (fun z => eval z Q₀) =
      toMero z₀ (fun z => eval z P) / toMero z₀ (fun z => eval z Q) by
        rw [pM P₀, pM Q₀, pM P, pM Q, show P₀ = g * P from hP, show Q₀ = g * Q from hQ, map_mul,
          map_mul, mul_div_mul_left _ _ hgM],
    (meroDeriv_isFieldDeriv z₀).map_div, meroDeriv_poly, meroDeriv_poly, mul_div_assoc',
    ← mul_div_mul_right (_ * _) _ hpQ, ← sq, ← add_div, div_eq_iff (pow_ne_zero 2 hpQ)] at hode
  simp only [pM, ← map_pow, ← map_mul, ← map_sub, ← map_add] at hode
  have hp := poly_toMero_injective z₀ hode
  have hd : Q ∣ derivative Q :=
    hcop.dvd_of_dvd_mul_left ⟨derivative P + S * P - A * Q, by linear_combination -hp⟩
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp <| by_contra fun h =>
    (natDegree_le_of_dvd hd fun z => h (derivative_eq_zero.mp z)).not_gt (natDegree_derivative_lt h)
  rw [derivative_C, mul_zero, sub_zero] at hp; let R := C c⁻¹ * P
  have hcc : C c⁻¹ * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ (C_ne_zero.mp hQ0), C_1]
  have hR : derivative R + S * R = A := by
    rw [derivative_C_mul, mul_left_comm S, ← mul_add, mul_right_cancel₀ hQ0
      (show (derivative P + S * P) * C c = A * C c * C c by linear_combination hp)]
    linear_combination A * hcc
  refine ⟨R, hR, fun hR0 => ?_⟩; have hS0 : S ≠ 0 := by rintro rfl; simp at hS
  rw [← hR, add_comm, natDegree_add_eq_left_of_natDegree_lt
    (by rw [natDegree_mul hS0 hR0]; have := natDegree_derivative_le R; omega),
    natDegree_mul hS0 hR0, add_comm]
private lemma exp_poly_germ (z₀ : ℂ) (Q : ℂ[X]) : toMero z₀ (fun z => exp (eval z Q)) ≠ 0 ∧
    toMero z₀ (fun z => eval z (derivative Q)) ∈ ratSubfield z₀ ∧
    meroDeriv z₀ (toMero z₀ (fun z => exp (eval z Q))) =
      toMero z₀ (fun z => eval z (derivative Q)) * toMero z₀ (fun z => exp (eval z Q)) := by
  have han := aexp (poly_analyticAt Q z₀)
  refine ⟨toMero_ne_zero_of_eval han (exp_ne_zero _), poly_mem_ratSubfield z₀ _, ?_⟩
  rw [meroDeriv_toMero_of_hasDerivAt han (Eventually.of_forall fun z =>
    (Q.hasDerivAt z).cexp.congr_deriv (mul_comm _ _)), toMero_mul (poly_analyticAt _ z₀) han]
private lemma exp_poly_step (z₀ : ℂ) {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) :
    MStep z₀ (ratSubfield z₀) (toMero z₀ (fun z => exp (eval z Q)))
      (toMero z₀ (fun z => eval z (derivative Q))) :=
  let ⟨h0, hdu, hd⟩ := exp_poly_germ z₀ Q
  .mk' le_rfl (ratSubfield_isDiffSubfield z₀) hdu h0 hd fun n hn ⟨y, hy, hy0, hly⟩ =>
    rat_no_logDeriv_poly z₀ (S := C (n : ℂ) * derivative Q)
      (mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 0)))
        fun h => by have := derivative_eq_zero.mp h; omega) ⟨y, hy, hy0, by
      simp only [hly, toMero_natCast, ← toMero_mul analyticAt_const (poly_analyticAt _ z₀),
        eval_mul, eval_C]⟩
private lemma exp_linear_step (z₀ : ℂ) {ω : ℂ} (hω : ω ≠ 0) :
    MStep z₀ (ratSubfield z₀) (toMero z₀ (fun z => exp (ω * z))) (constMero z₀ ω) := by
  rw [constMero_eq]; have h := exp_poly_step z₀ (Q := C ω * X) (by rw [natDegree_C_mul_X ω hω])
  simpa only [eval_mul, eval_C, eval_X, derivative_C_mul, derivative_X, mul_one] using h
private lemma toMero_exp_int (z₀ : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (k : ℤ) :
    toMero z₀ (fun z => exp ((k : ℂ) * g z)) = toMero z₀ (fun z => exp (g z)) ^ k := by
  simp only [exp_int_mul]; cases k with
  | ofNat n => exact toMero_pow (aexp hg) n
  | negSucc n =>
    rw [zpow_negSucc, ← toMero_pow (aexp hg),
      ← toMero_inv ((aexp hg).fun_pow _) (pow_ne_zero _ (exp_ne_zero _))]; rfl
private def NoMeroPrim (z₀ : ℂ) (g' : ℂ → ℂ) : Prop :=
  ∃ (K : Subfield (MeroGerm z₀)) (hK : IsDiffSubfield (meroDeriv z₀) K) (hg : toMero z₀ g' ∈ K),
    ratSubfield z₀ ≤ K ∧ ¬ HasLiouvilleForm (fun x : K => ⟨meroDeriv z₀ x.1, hK x.1 x.2⟩) ⟨_, hg⟩
private lemma not_liouville_of_deriv {g g' : ℂ → ℂ} (hg' : AnalyticOnNhd ℂ g' Set.univ)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t) (hno : ∀ z₀, NoMeroPrim z₀ g') :
    ¬ IsLiouvilleElementary g := fun ⟨h, hq, U, hUo, hUc, h0U, hhan, z₀, hzU, hha, L, hL, hhL⟩ => by
  obtain ⟨K, hK, hgK, h0K, hnLF⟩ := hno z₀
  have hall := (hhan.deriv.sub fun z _ => hg' z trivial)
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0U
      (by filter_upwards [hq.deriv, hd] with t h1 h2; simp [h1, h2.deriv])
  exact hnLF <| hasLiouvilleForm_of_elem_primitive (meroDeriv_isFieldDeriv z₀)
    (ratSubfield_const z₀) h0K hK hL hgK hhL <| (meroDeriv_toMero hha).trans <|
      toMero_congr <| eventually_of_mem (hUo.mem_nhds hzU) fun _ hz => sub_eq_zero.mp (hall hz)
private lemma hasLiouvilleForm_sub_deriv {F : Type*} [Field F] {DF : F → F} (hDF : IsFieldDeriv DF)
    {g v : F} (hg : HasLiouvilleForm DF g) : HasLiouvilleForm DF (g - DF v) :=
  let ⟨w, m, c, u, hc, hu, heq⟩ := hg; ⟨w - v, m, c, u, hc, hu, by rw [heq, hDF.map_sub]; ring⟩
private noncomputable def intPoly (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), monomial (k + 1) (P.coeff k / ((k : ℂ) + 1))
private lemma intPoly_eval_zero (P : ℂ[X]) : eval 0 (intPoly P) = 0 := by
  simp [intPoly, eval_finsetSum]
open Finset in
private lemma derivative_intPoly (P : ℂ[X]) : derivative (intPoly P) = P := by
  ext m; simp only [intPoly, derivative_sum, derivative_monomial, finsetSum_coeff, coeff_monomial,
    Nat.add_sub_cancel]
  by_cases hm : m < P.natDegree + 1
  · rw [sum_eq_single m (fun _ _ hk => if_neg hk) (by simp [hm]), if_pos rfl, Nat.cast_add,
      Nat.cast_one, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero m)]
  · rw [sum_eq_zero fun k hk => if_neg (by have := mem_range.mp hk; omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]
private lemma MStep.no_coeff {z₀ K θ du} (h : MStep z₀ K θ du) (P₀ : ℂ[X]) {g' : ℂ → ℂ}
    {ι : Type*} (s : Finset ι) {k : ℤ} (hk : k ≠ 0) {a : MeroGerm z₀} (ha : a ∈ K)
    (b : ι → MeroGerm z₀) (hb : ∀ i ∈ s, b i ∈ K) (ev : ι → ℤ) (hev : ∀ i ∈ s, ev i ≠ k)
    (hsp : toMero z₀ g' = evalMero z₀ P₀ + (a * θ ^ k + ∑ i ∈ s, b i * θ ^ ev i))
    (hno : ∀ u ∈ K, meroDeriv z₀ u + (k : MeroGerm z₀) * du * u ≠ a) : NoMeroPrim z₀ g' := by
  have hr : a * θ ^ k + ∑ i ∈ s, b i * θ ^ ev i ∈ adjSub K θ :=
    add_mem (mul_mem (adjSub_le ha) (zpow_mem mem_adjSub k))
      (sum_mem fun i hi => mul_mem (adjSub_le (hb i hi)) (zpow_mem mem_adjSub _))
  refine ⟨_, h.2.diff, hsp ▸ add_mem (h.le (poly_mem_ratSubfield z₀ P₀)) hr, h.le, fun hLF => ?_⟩
  have hLF' : HasLiouvilleForm (fun x : adjSub K θ => ⟨meroDeriv z₀ x.1, h.2.diff x.1 x.2⟩)
      ⟨_, hr⟩ := by
    convert hasLiouvilleForm_sub_deriv ((meroDeriv_isFieldDeriv z₀).restrict h.2.diff)
      (v := ⟨_, h.le (poly_mem_ratSubfield z₀ (intPoly P₀))⟩) hLF using 1
    exact Subtype.ext (by
      change _ = toMero z₀ g' - meroDeriv z₀ _
      rw [meroDeriv_poly, derivative_intPoly, hsp]; exact (add_sub_cancel_left _ _).symm)
  obtain ⟨u, hu, he⟩ := h.2.risch_coeff s hk ha b hb ev hev hr rfl hLF'; exact hno u hu he.symm
private lemma MStep.no_pm {z₀ K θ du} (h : MStep z₀ K θ du) (P₀ : ℂ[X]) {g' : ℂ → ℂ}
    {a₁ a₂ : MeroGerm z₀} (ha₁ : a₁ ∈ K) (ha₂ : a₂ ∈ K)
    (hsp : toMero z₀ g' = evalMero z₀ P₀ + (a₁ * θ + a₂ * θ⁻¹))
    (hno : ∀ u ∈ K, meroDeriv z₀ u + du * u ≠ a₁) : NoMeroPrim z₀ g' :=
  h.no_coeff P₀ ({0} : Finset (Fin 1)) (k := 1) one_ne_zero ha₁ (fun _ => a₂) (fun _ _ => ha₂)
    (fun _ => -1) (by simp) (by simpa using hsp) (by simpa using hno)
private lemma not_liouville_poly_exp {g : ℂ → ℂ} (P₀ A Q : ℂ[X]) (hQ : 2 ≤ Q.natDegree)
    (hA0 : A ≠ 0) (hAd : A.natDegree < Q.natDegree - 1)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (eval t P₀ + eval t A * exp (eval t Q)) t) :
    ¬ IsLiouvilleElementary g :=
  not_liouville_of_deriv (fun z _ => (poly_analyticAt P₀ z).fun_add
    ((poly_analyticAt A z).fun_mul (aexp (poly_analyticAt Q z)))) hd fun z₀ =>
    (exp_poly_step z₀ (Q := Q) (by omega)).no_pm P₀ (poly_mem_ratSubfield z₀ A) (zero_mem _)
      (by rw [zero_mul, add_zero, toMero_add (poly_analyticAt P₀ z₀) ((poly_analyticAt A z₀).fun_mul
            (aexp (poly_analyticAt Q z₀))), toMero_mul (poly_analyticAt A z₀)
            (aexp (poly_analyticAt Q z₀))]; rfl) fun u hu he => by
        have := natDegree_derivative Q
        obtain ⟨R, hR, hRd⟩ := rat_risch_poly_ode z₀ (by omega) hu he
        have := hRd fun h0 => hA0 (by rw [← hR, h0, derivative_zero, mul_zero, add_zero]); omega
private noncomputable def prefixPoly : ℕ → ℂ[X] | 0 => 0 | k + 1 => intPoly (1 + prefixPoly k)
open Finset in
private lemma prefixPoly_props (k : ℕ) : eval 0 (prefixPoly k) = 0 ∧ (prefixPoly k).natDegree ≤ k ∧
    (1 ≤ k → (prefixPoly k).coeff k ≠ 0) := by
  induction k with
  | zero => simp [prefixPoly]
  | succ k ih =>
    refine ⟨by simp [prefixPoly, intPoly_eval_zero], ?_, fun _ => ?_⟩
    · dsimp only [prefixPoly, intPoly]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj =>
        (natDegree_monomial_le (a := _)).trans ?_)
      have := (natDegree_add_le 1 (prefixPoly k)).trans (max_le (by simp) ih.2.1)
      have := mem_range.mp hj; omega
    · have hck : (1 + prefixPoly k).coeff k ≠ 0 := match k with
        | 0 => by simp [prefixPoly] | k + 1 => by simpa [coeff_one] using ih.2.2 k.succ_pos
      simp only [prefixPoly, intPoly, finsetSum_coeff, coeff_monomial, Nat.add_right_cancel_iff]
      rw [sum_eq_single k (fun _ _ hj => if_neg hj)
        (fun h => absurd (mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hck))) h),
        if_pos rfl]
      exact div_ne_zero hck (Nat.cast_add_one_ne_zero k)
open Finset in
/-- For every `n ≥ 1`, an entire ODE has elementary polynomial iterates for `k < n` only. -/
theorem question2_polynomial_prefix_irreversible {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : ℂ × ℂ → ℂ) (φ : ℕ → ℂ → ℂ),
      IsElementary2At f (0, 0) ∧ IsElementary2Analytic f ∧ IsPicardSeq f φ ∧
      (∀ k < n, IsElementaryAt (φ k) 0 ∧ IsElementaryAnalytic (φ k)) ∧
      ¬ IsLiouvilleElementary (φ n) ∧ ¬ IsElementaryAnalytic (φ n) ∧
      (∀ m ≥ n, ¬ IsLiouvilleAt (φ m) 0 ∧ ¬ IsElementaryAt (φ m) 0) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn; let d := r * r + 2
  let f (p : ℂ × ℂ) :=
    1 + p.2 + exp (p.1 ^ d) * ∏ j ∈ Finset.range r, (p.2 - eval p.1 (prefixPoly j))
  have hfe : IsElementary2At f (0, 0) := ((IsElementary2At.const 1 _).add (.snd _)).add
    (((IsElementary2At.fst _).pow d).cexp.mul (.finset_prod _ _ _ fun j _ =>
      (IsElementary2At.snd _).sub (.of_fst (p₀ := (0, 0)) (.poly _ 0))))
  obtain ⟨φ, hφ, _⟩ := (exists_unique_picardSeq hfe.analyticAt).1
  have hpre (k) (hk : k ≤ r) : φ k =ᶠ[𝓝 0] fun t => eval t (prefixPoly k) := by
    induction k with
    | zero => simpa [prefixPoly] using hφ.1
    | succ k ih =>
      refine eventuallyEq_of_hasDerivAt_eq ((hφ.2 k).1.trans (prefixPoly_props _).1.symm)
        (hφ.2 k).2 ((ih (by omega)).mono fun t ht => ((prefixPoly (k + 1)).hasDerivAt t).congr_deriv
          <| ?_)
      have hp0 := prod_eq_zero (mem_range.mpr (by omega : k < r))
        (f := fun j => φ k t - eval t (prefixPoly j)) (by rw [ht, sub_self])
      dsimp only [f]
      rw [hp0, mul_zero, add_zero, prefixPoly, derivative_intPoly, eval_add, eval_one, ht]
  let A : ℂ[X] := ∏ j ∈ Finset.range r, (prefixPoly r - prefixPoly j)
  have hA0 : A ≠ 0 := prod_ne_zero_iff.mpr fun j hj h0 =>
    have hjr := mem_range.mp hj; (prefixPoly_props r).2.2 (by omega) <| by
      rw [sub_eq_zero.mp h0, coeff_eq_zero_of_natDegree_lt ((prefixPoly_props j).2.1.trans_lt hjr)]
  have hAd : A.natDegree ≤ r * r := (natDegree_prod_le _ _).trans <| (sum_le_sum fun j hj =>
    (natDegree_sub_le _ _).trans (max_le (prefixPoly_props r).2.1
      ((prefixPoly_props j).2.1.trans (mem_range.mp hj).le))).trans (by simp)
  have hnL := not_liouville_poly_exp (1 + prefixPoly r) A (X ^ d) (by rw [natDegree_X_pow]; omega)
    hA0 (by rw [natDegree_X_pow]; omega) <| by
      filter_upwards [(hφ.2 r).2, hpre r le_rfl] with t hd ht
      exact hd.congr_deriv (by simp [f, A, ht, eval_prod, mul_comm])
  let Py : ℂ[X][X] := ∏ j ∈ Finset.range r, (X - C (prefixPoly j))
  have hdPy : Py.natDegree < r + 2 := Nat.lt_succ_of_le <| Nat.le_succ_of_le <|
    (natDegree_prod_le _ _).trans <| (sum_le_sum fun _ _ => (natDegree_sub_le (X : ℂ[X][X]) _).trans
      (max_le natDegree_X_le (by simp))).trans (by simp)
  let ac (i : Fin (r + 2)) (t : ℂ) := (if i.1 < 2 then 1 else 0) + exp (t ^ d) * eval t (Py.coeff i)
  have hac (i) : IsLiouvilleAt (ac i) 0 := isElementaryAt_isLiouvilleAt <|
    (IsElementaryAt.const _ 0).add (((IsElementaryAt.id 0).pow d).cexp.mul (.poly _ 0))
  have hrat : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), f p * ∑ j : Fin 1, (1 : ℂ) * p.2 ^ j.1 =
      ∑ i : Fin (r + 2), ac i p.1 * p.2 ^ i.1 := Eventually.of_forall fun p => by
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, ac, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum]
    have h1 : ∑ i : Fin (r + 2), (if i.1 < 2 then (1 : ℂ) else 0) * p.2 ^ i.1 = 1 + p.2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (if k < 2 then (1 : ℂ) else 0) * p.2 ^ k),
        ← Finset.sum_subset (range_mono (by omega : 2 ≤ r + 2))
          (fun k _ hk => by rw [if_neg (by simpa using hk), zero_mul]),
        sum_range_succ, sum_range_one]; simp
    have h2 : ∑ k ∈ Finset.range (r + 2), eval p.1 (Py.coeff k) * p.2 ^ k =
        ∏ j ∈ Finset.range r, (p.2 - eval p.1 (prefixPoly j)) :=
      (eval₂_eq_sum_range' (f := evalRingHom p.1) (x := p.2) hdPy).symm.trans
        (by change (eval₂RingHom (evalRingHom p.1) p.2) Py = _; simp [Py, map_prod])
    rw [h1, Fin.sum_univ_eq_sum_range (fun k => eval p.1 (Py.coeff k) * p.2 ^ k), h2]
  exact ⟨f, φ, hfe, hfe.isElementary2Analytic, hφ, fun k hk => by
      have he := (IsElementaryAt.poly _ 0).congr (hpre k (by omega)).symm
      exact ⟨he, he.isElementaryAnalytic⟩,
    hnL, mt isElementaryAnalytic_isLiouville hnL, picard_nonelementary_irreversible hfe.analyticAt
      hac (fun _ => isLiouvilleAt_const 1 0) (by simp) hrat hφ
      (mt isLiouvilleAt_isLiouvilleElementary hnL)⟩

/-- Complete answer to MathOverflow 484201 Question 2: failure index `n` occurs iff `1 ≤ n`. -/
theorem mathoverflow_484201_question2 :
    ∀ n : ℕ,
      (∃ (f : ℂ × ℂ → ℂ) (φ : ℕ → ℂ → ℂ),
        IsElementary2Analytic f ∧ IsPicardSeq f φ ∧
        (∀ k < n, IsElementaryAnalytic (φ k)) ∧
        ¬ IsElementaryAnalytic (φ n)) ↔ 1 ≤ n := by
  rintro (_ | n)
  · exact ⟨fun ⟨_, _, _, hφ, _, hn⟩ =>
      (hn ((IsElementaryAt.const 0 0).congr hφ.1.symm).isElementaryAnalytic).elim, by omega⟩
  · exact ⟨fun _ => n.succ_pos, fun hn =>
      let ⟨f, φ, _, hfa, hφ, hlt, _, hnot, _⟩ := question2_polynomial_prefix_irreversible hn
      ⟨f, φ, hfa, hφ, fun k hk => (hlt k hk).2, hnot⟩⟩
private lemma const_linear_irrev {a : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (ha : ∀ z, IsElementaryAt a z)
    {φ} (hφ : IsPicardSeq (fun p => a p.1 + c * p.2) φ) {n} (hn : ¬ IsLiouvilleElementary (φ n)) :
    ∀ m ≥ n, ¬ IsLiouvilleElementary (φ m) :=
  picard_linear_nonelementary_irreversible (b := fun _ => c) (F := ∅) (by simp)
    (fun z _ => isElementaryAt_isLiouvilleAt (ha z)) (fun z _ => isLiouvilleAt_const c z)
    ⟨0, by simp [hc]⟩ hφ hn
private noncomputable def hermiteStep : ℕ → ℂ[X]
  | 0 => 1 | j + 1 => derivative (hermiteStep j) + 2 * X * hermiteStep j
open Finset in
/-- Constant-linear realization of every Picard failure index `n ≥ 1` with irreversibility. -/
theorem question2_constant_linear_family {n : ℕ} (hn : 1 ≤ n) :
    ∃ (a : ℂ → ℂ) (φ : ℕ → ℂ → ℂ),
      IsElementaryAt a 0 ∧ IsPicardSeq (fun p => a p.1 + p.2) φ ∧
      (∀ k < n, IsElementaryAt (φ k) 0 ∧ IsElementaryAnalytic (φ k)) ∧
      (∀ m ≥ n, ¬ IsLiouvilleElementary (φ m) ∧ ¬ IsElementaryAnalytic (φ m)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let e2 (z) : IsElementaryAt (fun t => exp (t ^ 2)) z := ((IsElementaryAt.id z).pow 2).cexp
  let a (t) := eval t (hermiteStep r) * exp (t ^ 2)
  have ha (z) : IsElementaryAt a z := (IsElementaryAt.poly _ z).mul (e2 z)
  obtain ⟨φ, hφ, _⟩ := (exists_unique_picardSeq
    ((IsElementary2At.of_fst (p₀ := (0, 0)) (ha 0)).add (.snd _)).analyticAt).1
  let remP : ℕ → ℂ[X] := Nat.rec 0 fun j q => intPoly q - C (eval 0 (hermiteStep (r - (j + 1))))
  let J (s t) := eval t (hermiteStep (r - s)) * exp (t ^ 2) + eval t (remP s)
  have hJd (s) (hs : s < r) (t) : HasDerivAt (J (s + 1)) (J s t) t :=
    ((((hermiteStep _).hasDerivAt t).mul (hasDerivAt_pow 2 t).cexp).congr_deriv
      (by rw [← show r - (s + 1) + 1 = r - s by omega]; simp [hermiteStep]; ring)).add
      (by simpa [remP, derivative_intPoly] using (remP (s + 1)).hasDerivAt t)
  let E (k t) := ∑ s ∈ Finset.range k, J (s + 1) t
  have hEe (k z) : IsElementaryAt (E k) z :=
    .finset_sum _ _ z fun _ _ => ((IsElementaryAt.poly _ z).mul (e2 z)).add (.poly _ z)
  have hφe (k) (hk : k ≤ r) : φ k =ᶠ[𝓝 0] E k := by
    induction k with
    | zero => simpa [E] using hφ.1
    | succ k ih =>
      exact eventuallyEq_of_hasDerivAt_eq
        ((hφ.2 k).1.trans (by simp [E, J, remP, intPoly_eval_zero])) (hφ.2 k).2
        ((ih (by omega)).mono fun t ht => (HasDerivAt.fun_sum fun s hs => hJd s
          (by have := mem_range.mp hs; omega) t).congr_deriv
            (by rw [sum_range_succ' (J · t), ht]; simp [E, J, remP, a, add_comm]))
  have hns := not_liouville_poly_exp (g := fun w => φ (r + 1) w - E r w) (remP r) 1 (X ^ 2)
    (by simp) one_ne_zero (by simp) <| by
      filter_upwards [(hφ.2 r).2, hφe r le_rfl] with t hd ht
      refine (hd.sub (.fun_sum fun s hs => hJd s (mem_range.mp hs) t)).congr_deriv ?_
      rw [ht, show a t = J 0 t by simp [J, remP, a],
        show eval t (remP r) + eval t (1 : ℂ[X]) * exp (eval t (X ^ 2 : ℂ[X])) = J r t by
          simp [J, hermiteStep, add_comm]]
      linear_combination sum_range_succ (J · t) r - sum_range_succ' (J · t) r
  have hirr := const_linear_irrev one_ne_zero ha (by simpa only [one_mul] using hφ)
    fun ⟨h, hq, U, ho, hc, h0, han, z₀, hz, hL⟩ => hns ⟨fun z => h z - E r z, hq.sub .rfl, U, ho,
      hc, h0, han.sub fun z _ => (hEe r z).analyticAt, z₀, hz,
      isLiouvilleAt_sub hL (isElementaryAt_isLiouvilleAt (hEe r z₀))⟩
  exact ⟨a, φ, ha 0, hφ, fun k hk =>
      let he := (hEe k 0).congr (hφe k (by omega)).symm; ⟨he, he.isElementaryAnalytic⟩,
    fun m hm => ⟨hirr m hm, mt isElementaryAnalytic_isLiouville (hirr m hm)⟩⟩
private lemma affine_exp_phi3_obstruction {c₀ cp cm α : ℂ} (hα : α ≠ 0) (hcp : cp ≠ 0)
    (hv : c₀ + cp + cm ≠ 0) {g : ℂ → ℂ} (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (let v := c₀ + cp + cm
      let ψ₂ := c₀ * t + cp / (α * v) * (exp (α * v * t) - 1) -
        cm / (α * v) * (exp (-(α * v * t)) - 1)
      c₀ + cp * exp (α * ψ₂) + cm * exp (-(α * ψ₂))) t)
    (hL : IsLiouvilleElementary g) : cm = 0 ∧ ∃ m : ℕ, 2 ≤ m ∧ c₀ = (m : ℂ) * (c₀ + cp + cm) := by
  by_contra hnot; let v := c₀ + cp + cm; have hαv := mul_ne_zero hα hv
  let κ := exp (-(cp / v) + cm / v)
  let E₂ (z : ℂ) := exp (cp / v * exp (α * v * z) - cm / v * exp (-(α * v) * z))
  have hEa (z) : AnalyticAt ℂ E₂ z := by dsimp [E₂]; fun_prop
  have hEd (z) : HasDerivAt E₂
      ((α * cp * exp (α * v * z) + α * cm * exp (-(α * v) * z)) * E₂ z) z := by
    have hl (β : ℂ) := ((hasDerivAt_id z).const_mul β).cexp
    exact ((((hl _).const_mul _).sub ((hl _).const_mul _)).cexp).congr_deriv
      (by change E₂ z * _ = _; simp only [id, mul_one]; field_simp [show v ≠ 0 from hv]; ring)
  let g' (z) := c₀ + (cp * κ * exp (α * c₀ * z) * E₂ z + cm * κ⁻¹ * exp (-(α * c₀) * z) * (E₂ z)⁻¹)
  refine not_liouville_of_deriv (g' := g')
    (fun z _ => by have := (hEa z).fun_inv (exp_ne_zero _); have := hEa z; fun_prop)
    (hd.mono fun t ht => ht.congr_deriv <| by
      dsimp only
      rw [show α * (c₀ * t + cp / (α * v) * (exp (α * v * t) - 1) - cm / (α * v) *
        (exp (-(α * v * t)) - 1)) = -(cp / v) + cm / v + α * c₀ * t + (cp / v * exp (α * v * t) -
        cm / v * exp (-(α * v) * t)) by rw [neg_mul (α * v)]; field_simp [hα, hv]; ring]
      simp only [g', E₂, κ, exp_add, exp_neg, mul_inv, neg_mul]; ring) (fun z₀ => ?_) hL
  have hnc {x} (hx : x ≠ 0) := rat_no_logDeriv_poly z₀ (S := C x) (C_ne_zero.mpr hx)
  let Θ (ω : ℂ) := toMero z₀ (fun z => exp (ω * z))
  have hexp {ω β : ℂ} {k : ℤ} (h : (k : ℂ) * ω = β) :
      toMero z₀ (fun z => exp (β * z)) = Θ ω ^ k := by
    simpa only [Θ, ← mul_assoc, h] using toMero_exp_int z₀ (g := (ω * ·)) (by fun_prop) k
  have hgm : toMero z₀ g' = evalMero z₀ (C c₀) + (constMero z₀ (cp * κ) * Θ (α * c₀) *
      toMero z₀ E₂ + constMero z₀ (cm * κ⁻¹) * Θ (-(α * c₀)) * (toMero z₀ E₂)⁻¹) := by
    have := hEa z₀; have := this.fun_inv (exp_ne_zero _)
    rw [toMero_add (by fun_prop) (by fun_prop), toMero_add (by fun_prop) (by fun_prop),
      toMero_mul (h := E₂) (by fun_prop) (by fun_prop),
      toMero_mul (h := fun z => (E₂ z)⁻¹) (by fun_prop) (by fun_prop), toMero_cmul _ (by fun_prop),
      toMero_cmul _ (by fun_prop), toMero_inv (hEa z₀) (exp_ne_zero _), ← constMero_eq]; rfl
  have hcore {Kb ω} {q : ℕ} (hE₁ : MStep z₀ Kb (Θ ω) (constMero z₀ ω)) (hq : 1 ≤ q)
      (hqω : (q : ℂ) * ω = α * v) (p : ℤ) {a₁ a₂} (ha₁ : a₁ ∈ Kb) (ha₂ : a₂ ∈ Kb) (ha₁0 : a₁ ≠ 0)
      (hsp : toMero z₀ g' = evalMero z₀ (C c₀) +
        (a₁ * Θ ω ^ p * toMero z₀ E₂ + a₂ * Θ ω ^ (-p) * (toMero z₀ E₂)⁻¹))
      (hnl : ∀ s : ℤ, s ≠ 0 →
        ¬ ∃ w ∈ Kb, w ≠ 0 ∧ meroDeriv z₀ w / w = (s : MeroGerm z₀) * constMero z₀ ω)
      (hnr : ¬ (cm = 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ p = (m : ℤ) * q)) :=
    have hbp0 := constMero_ne (z₀ := z₀) (mul_ne_zero hα hcp)
    have hcK (x) := hE₁.1 (constMero_mem z₀ x)
    (hE₁.laurent (toMero_ne_zero_of_eval (hEa z₀) (exp_ne_zero _)) (hcK _) (hcK _) hbp0 hq <| by
      have := hEa z₀
      rw [meroDeriv_toMero_of_hasDerivAt this (Eventually.of_forall hEd),
        toMero_mul (by fun_prop) this, toMero_add (by fun_prop) (by fun_prop),
        toMero_cmul _ (by fun_prop), toMero_cmul _ (by fun_prop),
        hexp (ω := ω) (β := α * v) (k := (q : ℤ)) (by rw [Int.cast_natCast, hqω]),
        hexp (ω := ω) (β := -(α * v)) (k := -(q : ℤ))
          (by rw [Int.cast_neg, Int.cast_natCast, neg_mul, hqω])]).no_pm (C c₀)
      (mul_mem (adjSub_le ha₁) (zpow_mem mem_adjSub _))
      (mul_mem (adjSub_le ha₂) (zpow_mem mem_adjSub _)) hsp fun u hu he =>
      match hE₁.2.dichotomy (hcK _) (hcK _) ha₁ hbp0 ha₁0 hq p hu he with
      | ⟨_, .inl ⟨s, hs0, hsw⟩⟩ => hnl s hs0 hsw
      | ⟨h0, .inr hr⟩ =>
          hnr ⟨(mul_eq_zero.mp (by_contra fun h => constMero_ne h h0)).resolve_left hα, hr⟩
  have ha₁0 := constMero_ne (z₀ := z₀) (c := cp * κ) (mul_ne_zero hcp (exp_ne_zero _))
  by_cases hrat : ∃ q : ℕ, 1 ≤ q ∧ ∃ p : ℤ, (q : ℂ) * c₀ = (p : ℂ) * v
  · obtain ⟨q, hq, p, hpq⟩ := hrat; have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let ω := α * v / q; have hω := div_ne_zero hαv hq0
    have hqω : (q : ℂ) * ω = α * v := mul_div_cancel₀ _ hq0
    have hpω : (p : ℂ) * ω = α * c₀ :=
      mul_right_cancel₀ hq0 (by linear_combination p * hqω - α * hpq)
    refine hcore (exp_linear_step z₀ hω) hq hqω p (constMero_mem z₀ _) (constMero_mem z₀ _) ha₁0
      (by dsimp only [Θ] at hgm; rw [hgm, hexp hpω, hexp (ω := ω) (β := -(α * c₀)) (k := -p)
        (by push_cast; linear_combination -hpω)])
      (fun s hs0 ⟨w, hw, hw0, he⟩ => hnc (mul_ne_zero (Int.cast_ne_zero.mpr hs0) hω)
        ⟨w, hw, hw0, by rw [he, ← map_intCast (constMero z₀), ← map_mul]; rfl⟩)
      fun ⟨h0, m, _, hm⟩ => ?_
    have hc₀m : c₀ = (m : ℂ) * v := mul_left_cancel₀ hq0 (by rw [hpq, hm]; push_cast; ring)
    exact hnot ⟨h0, m, by
      by_contra; obtain rfl : m = 1 := by omega
      exact hcp (by dsimp [v] at hc₀m; linear_combination -hc₀m - h0), hc₀m⟩
  · have hE₀ := exp_linear_step z₀ (mul_ne_zero hα fun h =>
      hrat ⟨1, le_rfl, 0, by rw [show c₀ = 0 from h, mul_zero, Int.cast_zero, zero_mul]⟩)
    have hnl (s : ℤ) (hs0 : s ≠ 0) : ¬ ∃ w ∈ adjSub (ratSubfield z₀) (Θ (α * c₀)), w ≠ 0 ∧
        meroDeriv z₀ w / w = (s : MeroGerm z₀) * constMero z₀ (α * v) := fun ⟨w, hw, hw0, he⟩ => by
      obtain ⟨k, w₀, hw₀, hw₀0, he₀⟩ :=
        hE₀.2.logDeriv hw hw0 (mul_mem (intCast_mem _ s) (constMero_mem z₀ _)) he
      have hl : (s : ℂ) * v - k * c₀ = 0 := by_contra fun hne => hnc (mul_ne_zero hα hne)
        ⟨w₀, hw₀, hw₀0, by
          rw [eq_sub_of_add_eq he₀.symm, ← map_intCast (constMero z₀), ← map_intCast (constMero z₀),
            ← map_mul, ← map_mul, ← map_sub]; exact congrArg (constMero z₀) (by ring)⟩
      have hk0 : k ≠ 0 := fun h => mul_ne_zero (Int.cast_ne_zero.mpr hs0) hv (by simpa [h] using hl)
      rcases k.natAbs_eq with hk | hk <;> refine hrat ⟨k.natAbs, Int.natAbs_pos.mpr hk0, ?_⟩
      · exact ⟨s, by rw [← Int.cast_natCast, ← hk]; linear_combination -hl⟩
      · exact ⟨-s, by
          have h1 := congrArg (Int.cast (R := ℂ)) hk; rw [Int.cast_neg, Int.cast_natCast] at h1
          rw [Int.cast_neg]; linear_combination hl + c₀ * h1⟩
    have hE₁' := exp_linear_step z₀ hαv
    exact hcore (.mk' hE₀.le hE₀.2.diff (adjSub_le (constMero_mem z₀ _)) hE₁'.2.ne_zero
        hE₁'.2.2.2.2.2.1 fun n hn ⟨y, hy, hy0, hly⟩ =>
          hnl n (by omega) ⟨y, hy, hy0, by rwa [Int.cast_natCast]⟩)
      le_rfl (by simp only [Nat.cast_one, one_mul]; rfl) 0
      (mul_mem (adjSub_le (constMero_mem z₀ (cp * κ))) mem_adjSub)
      (mul_mem (adjSub_le (constMero_mem z₀ (cm * κ⁻¹))) (inv_mem mem_adjSub))
      (mul_ne_zero ha₁0 hE₀.2.ne_zero)
      (by dsimp only [Θ] at hgm ⊢
          rw [hgm, hexp (ω := α * c₀) (β := -(α * c₀)) (k := -1) (by ring), zpow_neg_one,
            zpow_zero, mul_one, neg_zero, zpow_zero, mul_one])
      hnl fun ⟨_, _, _, h0⟩ => by omega
private lemma affine_exp_resonant_phi3_phi4 {α v : ℂ} (hα : α ≠ 0) (hv : v ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    {φ : ℕ → ℂ → ℂ} (hφ : IsPicardSeq (fun p => (m : ℂ) * v + (1 - (m : ℂ)) * v * exp (α * p.2)) φ)
    (hφ2 : φ 2 =ᶠ[𝓝 0] fun t =>
      (m : ℂ) * v * t + (1 - (m : ℂ)) * v / (α * v) * (exp (α * v * t) - 1)) :
    IsElementaryAt (φ 3) 0 ∧ ¬ IsLiouvilleElementary (φ 4) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrf0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have h1mr : 1 - ((r + 1 : ℕ) : ℂ) = -(r : ℂ) := by push_cast; ring
  have hαv := mul_ne_zero hα hv; let mr : ℂ := ((r + 1 : ℕ) : ℂ)
  let S : ℂ[X] := ∑ j ∈ Finset.range (r + 1), monomial j ((r : ℂ) ^ j / j.factorial)
  let P₃ : ℂ[X] := C (r.factorial / (r : ℂ) ^ r * exp r) * S
  have hPo (u : ℂ) : eval u (derivative P₃) - r * eval u P₃ = -(r : ℂ) * exp r * u ^ r := by
    have hp : derivative S - C (r : ℂ) * S = -monomial r ((r : ℂ) ^ (r + 1) / r.factorial) := by
      ext k; simp only [S, coeff_sub, coeff_derivative, coeff_C_mul, coeff_neg, finsetSum_coeff,
        coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
      split_ifs with h1 h2 h3 <;> first | omega | skip
      · simp only [pow_succ', Nat.factorial_succ]; push_cast
        field_simp [Nat.cast_add_one_ne_zero (R := ℂ) k]
        simp only [sub_self, mul_zero, zero_div, neg_zero]
      · simp only [show k = r by omega, pow_succ', mul_div_assoc, zero_mul, zero_sub]
      · simp only [zero_mul, mul_zero, sub_zero, neg_zero]
    have hs := congrArg (eval u) hp; rw [eval_sub, eval_mul, eval_C, eval_neg, eval_monomial] at hs
    simp only [P₃, derivative_C_mul, eval_mul, eval_C, mul_left_comm (r : ℂ), ← mul_sub, hs,
      pow_succ (r : ℂ)]; field_simp [hr0, hrf0]
  let E₁ (z) := exp (α * v * z); let E₂ (z) := exp (-(r : ℂ) * E₁ z)
  let c₃' := -(r : ℂ) * exp r * (α * v)
  have hud (z) : HasDerivAt E₁ (α * v * E₁ z) z := by
    simpa [E₁, mul_comm] using ((hasDerivAt_id z).const_mul (α * v)).cexp
  have hE₂d (z) : HasDerivAt E₂ (-(r : ℂ) * (α * v) * E₁ z * E₂ z) z :=
    (((hud z).const_mul _).cexp).congr_deriv (by change E₂ z * _ = _; ring)
  have hPd (z) : HasDerivAt (fun w => eval (E₁ w) P₃ * E₂ w) (c₃' * E₁ z ^ (r + 1) * E₂ z) z :=
    (((P₃.hasDerivAt _).comp z (hud z)).mul (hE₂d z)).congr_deriv <| by
      change eval (E₁ z) (derivative P₃) * _ * E₂ z + eval (E₁ z) P₃ * _ = _
      rw [pow_succ']; linear_combination α * v * E₁ z * E₂ z * hPo (E₁ z)
  let c₀₃ := eval 1 P₃ * E₂ 0; let ψ₃ (t) := mr * v * t + α⁻¹ * (eval (E₁ t) P₃ * E₂ t - c₀₃)
  have hφ3 : φ 3 =ᶠ[𝓝 0] ψ₃ := eventuallyEq_of_hasDerivAt_eq
    ((hφ.2 2).1.trans (by simp [ψ₃, E₁, c₀₃]))
    (by filter_upwards [(hφ.2 2).2, hφ2] with t hd ht; rwa [ht] at hd)
    (Eventually.of_forall fun t => (((hasDerivAt_id t).const_mul (mr * v)).add
      (((hPd t).sub_const c₀₃).const_mul α⁻¹)).congr_deriv <| by
        rw [mul_one, h1mr, show α * (mr * v * t + -(r : ℂ) * v / (α * v) * (E₁ t - 1)) =
          mr * (α * v * t) + r + -(r : ℂ) * E₁ t by field_simp [hα, hv]; ring,
          exp_add, exp_add, exp_nat_mul]; dsimp only [mr, c₃', E₁, E₂]; field_simp [hα])
  have heu : IsElementaryAt E₁ 0 := .exp_mul (α * v) 0
  refine ⟨(((IsElementaryAt.id 0).cmul _).add (((((IsElementaryAt.poly P₃ _).comp heu).mul
    (heu.cmul _).cexp).sub (.const c₀₃ 0)).cmul α⁻¹)).congr hφ3.symm, ?_⟩
  let κ₃ := -(r : ℂ) * v * exp (-c₀₃); let E₃ (z) := exp (eval (E₁ z) P₃ * E₂ z)
  have hE₁a (z) : AnalyticAt ℂ E₁ z := by dsimp [E₁]; fun_prop
  have hE₂a (z) : AnalyticAt ℂ E₂ z := aexp (analyticAt_const.fun_mul (hE₁a z))
  have hE₃a (z) : AnalyticAt ℂ E₃ z :=
    aexp (((poly_analyticAt P₃ _).comp (g := (eval · P₃)) (hE₁a z)).fun_mul (hE₂a z))
  refine not_liouville_of_deriv (g' := fun z => mr * v + κ₃ * E₁ z ^ (r + 1) * E₃ z)
    (fun z _ => by have := hE₁a z; have := hE₃a z; fun_prop)
    (by filter_upwards [(hφ.2 3).2, hφ3] with t hd ht; refine hd.congr_deriv ?_
        rw [ht, h1mr, show α * ψ₃ t = -c₀₃ + mr * (α * v * t) + eval (E₁ t) P₃ * E₂ t by
          simp [ψ₃, mul_add, mul_inv_cancel_left₀ hα]; ring, exp_add, exp_add, exp_nat_mul]
        dsimp [κ₃, E₁, E₃]; ring) fun z₀ => ?_
  have hE₁ := exp_linear_step z₀ hαv; let Θ₁ := toMero z₀ E₁; let hpr := (hE₁a z₀).fun_pow (r + 1)
  have hb₂0 := constMero_ne (z₀ := z₀) (mul_ne_zero (neg_ne_zero.mpr hr0) hαv)
  have hE₂ := hE₁.mono (toMero_ne_zero_of_eval (hE₂a z₀) (exp_ne_zero _)) (constMero_mem z₀ _) hb₂0
    (by rw [meroDeriv_toMero_of_hasDerivAt (hE₂a z₀) (Eventually.of_forall hE₂d),
          toMero_mul (analyticAt_const.fun_mul (hE₁a z₀)) (hE₂a z₀), toMero_cmul _ (hE₁a z₀)])
  have hmp (x) : constMero z₀ x * Θ₁ ^ (r + 1) ∈ adjSub _ Θ₁ :=
    mul_mem (adjSub_le (constMero_mem z₀ x)) (pow_mem mem_adjSub _)
  have hmp0 {x} (hx : x ≠ 0) : constMero z₀ x * Θ₁ ^ (r + 1) ≠ 0 :=
    mul_ne_zero (constMero_ne hx) (pow_ne_zero _ hE₁.2.ne_zero)
  have hg₂0 := hmp0 (x := c₃') (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr0) (exp_ne_zero _)) hαv)
  have hE₃ := hE₂.mono (toMero_ne_zero_of_eval (hE₃a z₀) (exp_ne_zero _)) (hmp _) hg₂0 <| by
    have := hpr; have := hE₂a z₀
    rw [meroDeriv_toMero_of_hasDerivAt (hE₃a z₀) (Eventually.of_forall fun z =>
        (hPd z).cexp.congr_deriv (mul_comm _ _)), toMero_mul (by fun_prop) (hE₃a z₀),
      toMero_mul (by fun_prop) this, toMero_cmul _ hpr, toMero_pow (hE₁a z₀)]
  refine hE₃.no_pm (C (mr * v)) (adjSub_le (hmp κ₃)) (zero_mem _) (by
    have := hpr; have := hE₃a z₀
    rw [zero_mul, add_zero, toMero_add (by fun_prop) (by fun_prop), toMero_mul (by fun_prop) this,
      toMero_cmul _ hpr, toMero_pow (hE₁a z₀), ← constMero_eq]; rfl) fun u hu he =>
    match hE₂.2.dichotomy (hmp c₃') (zero_mem _) (hmp κ₃) hg₂0
      (hmp0 (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr0) hv) (exp_ne_zero _))) (q := 1) le_rfl 0
      hu (by simpa only [Nat.cast_one, zpow_one, zpow_zero, mul_one, zero_mul, add_zero] using he)
    with
    | ⟨_, .inl ⟨s, hs0, w, hw, hw0, hw'⟩⟩ => hE₁.2.no_laurent
        (mul_mem (intCast_mem _ s) (constMero_mem z₀ _)) (zero_mem _)
        (mul_ne_zero (Int.cast_ne_zero.mpr hs0) hb₂0) le_rfl
        ⟨w, hw, hw0, by simpa [mul_assoc] using hw'⟩
    | ⟨_, .inr ⟨_, _, h0⟩⟩ => by omega
private lemma eq_mul_id {g : ℂ → ℂ} {v : ℂ} (h0 : g 0 = 0) (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g v t) :
    g =ᶠ[𝓝 0] (v * ·) :=
  eventuallyEq_of_hasDerivAt_eq (h0.trans (mul_zero v).symm) hd
    (Eventually.of_forall fun t => by simpa using (hasDerivAt_id t).const_mul v)

/-- Autonomous ODEs have elementary `φ_0, φ_1`, and `y' = exp(y^2)` fails at sharp index `2`. -/
theorem autonomous_threshold_two :
    (∀ (g : ℂ → ℂ) (φ : ℕ → ℂ → ℂ), AnalyticAt ℂ g 0 →
      IsPicardSeq (fun p => g p.2) φ → IsElementaryAt (φ 0) 0 ∧ IsElementaryAt (φ 1) 0) ∧
    (∃ φ : ℕ → ℂ → ℂ, IsPicardSeq (fun p => exp (p.2 ^ 2)) φ ∧
      IsElementaryAt (φ 0) 0 ∧ IsElementaryAt (φ 1) 0 ∧
      ¬ IsLiouvilleElementary (φ 2) ∧ ¬ IsElementaryAnalytic (φ 2)) := by
  have h1e {g : ℂ → ℂ} {φ} (hφ : IsPicardSeq (fun p => g p.2) φ) : φ 1 =ᶠ[𝓝 0] (g 0 * ·) :=
    eq_mul_id (hφ.2 0).1 (by filter_upwards [(hφ.2 0).2, hφ.1] with t hd h0; simpa [h0] using hd)
  refine ⟨fun g φ _ hφ => ⟨(IsElementaryAt.const 0 0).congr hφ.1.symm,
    ((IsElementaryAt.id 0).cmul (g 0)).congr (h1e hφ).symm⟩, ?_⟩
  obtain ⟨φ, hφ, _⟩ :=
    (exists_unique_picardSeq (((IsElementary2At.snd (0, 0)).pow 2).cexp).analyticAt).1
  have h1 : φ 1 =ᶠ[𝓝 0] fun t => t := by simpa using h1e (g := fun y => exp (y ^ 2)) hφ
  have hn := not_liouville_poly_exp 0 1 (X ^ 2) (by simp) one_ne_zero (by simp)
    (by filter_upwards [(hφ.2 1).2, h1] with t hd ht; simpa [ht] using hd)
  exact ⟨φ, hφ, (IsElementaryAt.const 0 0).congr hφ.1.symm, (IsElementaryAt.id 0).congr h1.symm,
    hn, mt isElementaryAnalytic_isLiouville hn⟩

/-- Full Picard elementarity and resonance classification for `c₀ + cp exp(αy) + cm exp(-αy)`. -/
theorem affine_exp_trig_classification (c₀ cp cm α : ℂ) {φ : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq (fun p => c₀ + cp * exp (α * p.2) +
      cm * exp (-(α * p.2))) φ) :
    let v := c₀ + cp + cm
    let deg := α = 0 ∨ (cp = 0 ∧ cm = 0) ∨ v = 0
    let res := (cm = 0 ∧ ∃ m : ℕ, 2 ≤ m ∧ c₀ = (m : ℂ) * v) ∨
      (cp = 0 ∧ ∃ m : ℕ, 2 ≤ m ∧ c₀ = (m : ℂ) * v)
    ((∀ k, IsElementaryAt (φ k) 0) ↔ deg) ∧
    ((∀ k, IsElementaryAnalytic (φ k)) ↔ deg) ∧
    ((∀ k, IsLiouvilleElementary (φ k)) ↔ deg) ∧
    (¬ deg → (∀ k < 3, IsElementaryAt (φ k) 0) ∧
      (res → IsElementaryAt (φ 3) 0 ∧ ¬ IsLiouvilleElementary (φ 4)) ∧
      (¬ res → ¬ IsLiouvilleElementary (φ 3))) := by
  intro v deg res
  have hna (hnd : ¬ deg) : (∀ k < 3, IsElementaryAt (φ k) 0) ∧
      (res → IsElementaryAt (φ 3) 0 ∧ ¬ IsLiouvilleElementary (φ 4)) ∧
      (¬ res → ¬ IsLiouvilleElementary (φ 3)) := by
    have ⟨hα, hcc, hv⟩ :=
      (⟨mt .inl hnd, mt (.inr ∘ .inl) hnd, mt (.inr ∘ .inr) hnd⟩ : α ≠ 0 ∧ _ ∧ v ≠ 0)
    have hφ1 : φ 1 =ᶠ[𝓝 0] (v * ·) := eq_mul_id (hφ.2 0).1
      (by filter_upwards [(hφ.2 0).2, hφ.1] with t hd h0; simpa [h0, v] using hd)
    let ψ₂ (a b β t : ℂ) :=
      c₀ * t + a / (β * v) * (exp (β * v * t) - 1) - b / (β * v) * (exp (-(β * v) * t) - 1)
    have he (β t : ℂ) : HasDerivAt (fun w => exp (β * w) - 1) (exp (β * t) * β) t := by
      simpa using (((hasDerivAt_id t).const_mul β).cexp).sub_const 1
    have hφ2 : φ 2 =ᶠ[𝓝 0] ψ₂ cp cm α := eventuallyEq_of_hasDerivAt_eq
      ((hφ.2 1).1.trans (by simp [ψ₂]))
      (by filter_upwards [(hφ.2 1).2, hφ1] with t hd h1; simpa [h1, mul_assoc] using hd)
      (Eventually.of_forall fun t => ((((hasDerivAt_id t).const_mul c₀).add
        ((he _ t).const_mul _)).sub ((he _ t).const_mul _)).congr_deriv
          (by field_simp [hα, hv]; ring))
    have hφ' : IsPicardSeq (fun p => c₀ + cm * exp (-α * p.2) + cp * exp (-(-α * p.2))) φ := by
      convert hφ using 1; ext p; simp only [neg_mul, neg_neg]; ring
    have hφ2' : φ 2 =ᶠ[𝓝 0] ψ₂ cm cp (-α) :=
      hφ2.mono fun t h => h.trans (by simp only [ψ₂, neg_mul, neg_neg, div_neg]; ring)
    have he2 (β) : IsElementaryAt (fun t => exp (β * t) - 1) 0 :=
      (IsElementaryAt.exp_mul β 0).sub (.const 1 0)
    have hres {a b β} (hβ : β ≠ 0) (hb : b = 0) {m : ℕ} (hm : 2 ≤ m) (hc : c₀ = (m : ℂ) * v)
        (he' : a + b = cp + cm) (h2 : φ 2 =ᶠ[𝓝 0] ψ₂ a b β)
        (hf : IsPicardSeq (fun p => c₀ + a * exp (β * p.2) + b * exp (-(β * p.2))) φ) := by
      have ha : a = (1 - (m : ℂ)) * v := by dsimp [v] at hc ⊢; linear_combination -hc - hb + he'
      exact affine_exp_resonant_phi3_phi4 hβ hv hm (by simpa [hb, hc, ha] using hf)
        (by simpa [ψ₂, hb, hc, ha] using h2)
    have hobs {a b β} (hβ : β ≠ 0) (ha : a ≠ 0) (he' : c₀ + a + b = v)
        (hf : IsPicardSeq (fun p => c₀ + a * exp (β * p.2) + b * exp (-(β * p.2))) φ)
        (h2 : φ 2 =ᶠ[𝓝 0] ψ₂ a b β) (h3 : IsLiouvilleElementary (φ 3)) :
        b = 0 ∧ ∃ m : ℕ, 2 ≤ m ∧ c₀ = (m : ℂ) * v := by
      have ho := affine_exp_phi3_obstruction hβ ha (he'.symm ▸ hv)
        (by filter_upwards [(hf.2 2).2, h2] with t hd ht; simpa [ψ₂, he', ht, neg_mul] using hd) h3
      rwa [he'] at ho
    refine ⟨fun k hk => ?_, ?_, fun hnr h3 => if h : cp ≠ 0 then
      hnr (.inl (hobs hα h rfl hφ hφ2 h3)) else hnr (.inr (hobs (neg_ne_zero.mpr hα)
        (fun hm => hcc ⟨not_not.mp h, hm⟩) (add_right_comm c₀ cm cp) hφ' hφ2' h3))⟩
    · interval_cases k
      · exact (IsElementaryAt.const 0 0).congr hφ.1.symm
      · exact ((IsElementaryAt.id 0).cmul v).congr hφ1.symm
      · exact ((((IsElementaryAt.id 0).cmul c₀).add ((he2 _).cmul _)).sub
          ((he2 _).cmul _)).congr hφ2.symm
    · rintro (⟨h0, m, hm, hc⟩ | ⟨h0, m, hm, hc⟩)
      exacts [hres hα h0 hm hc rfl hφ2 hφ,
        hres (neg_ne_zero.mpr hα) h0 hm hc (add_comm _ _) hφ2' hφ']
  have hdeg (hd : deg) : ∀ k, IsElementaryAt (φ k) 0
    | 0 => (IsElementaryAt.const 0 0).congr hφ.1.symm
    | k + 1 => ((IsElementaryAt.id 0).cmul v).congr <| (Nat.rec (motive := fun j =>
        φ j =ᶠ[𝓝 0] fun t => if j = 0 then 0 else v * t) (by simpa using hφ.1) (fun j ih =>
          (eq_mul_id (v := v) (hφ.2 j).1 <| by
            filter_upwards [(hφ.2 j).2, ih] with t hdt _; refine hdt.congr_deriv ?_
            rcases hd with rfl | ⟨rfl, rfl⟩ | hv0 <;> simp [v, *]).trans
              (Eventually.of_forall fun _ => by simp))) (k + 1) |>.symm.trans
                (Eventually.of_forall fun _ => by simp)
  have hLd (h : ∀ k, IsLiouvilleElementary (φ k)) : deg := by
    by_contra hnd; obtain ⟨_, h1, h2⟩ := hna hnd
    by_cases hr : res; exacts [(h1 hr).2 (h 4), h2 hr (h 3)]
  have hL {g} := @isElementaryAnalytic_isLiouville g
  exact ⟨⟨fun h => hLd fun k => hL (h k).isElementaryAnalytic, hdeg⟩,
    ⟨fun h => hLd fun k => hL (h k), fun d k => (hdeg d k).isElementaryAnalytic⟩,
    ⟨hLd, fun d k => hL (hdeg d k).isElementaryAnalytic⟩, hna⟩

/-- Every nondegenerate autonomous affine trigonometric ODE has Picard failure index `3`. -/
theorem affine_trig_failure_three {c₀ a b ω : ℂ} (hω : ω ≠ 0) (hab : a ^ 2 + b ^ 2 ≠ 0)
    (hv : c₀ + a ≠ 0) {φ : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq (fun p => c₀ + a * cos (ω * p.2) + b * sin (ω * p.2)) φ) :
    (∀ k < 3, IsElementaryAt (φ k) 0) ∧
      ¬ IsLiouvilleElementary (φ 3) ∧ ¬ IsElementaryAnalytic (φ 3) := by
  let cp := (a - I * b) / 2; let cm := (a + I * b) / 2
  have hpr : 4 * cp * cm = a ^ 2 + b ^ 2 := by dsimp [cp, cm]; linear_combination -b ^ 2 * I_sq
  have h0 : cp ≠ 0 ∧ cm ≠ 0 :=
    ⟨fun h => hab (by simp [← hpr, h]), fun h => hab (by simp [← hpr, h])⟩
  have hf : (fun p : ℂ × ℂ => c₀ + a * cos (ω * p.2) + b * sin (ω * p.2)) =
      fun p => c₀ + cp * exp (I * ω * p.2) + cm * exp (-(I * ω * p.2)) := by
    ext p; simp only [cos, sin, cp, cm, mul_comm (ω * p.2) I, neg_mul, ← mul_assoc]
    field_simp [I_ne_zero]; ring
  have hc := (affine_exp_trig_classification c₀ cp cm (I * ω) (hf ▸ hφ)).2.2.2
    (by simp [I_ne_zero, hω, h0.1, show c₀ + cp + cm = c₀ + a by dsimp [cp, cm]; ring, hv])
  exact ⟨hc.1, hc.2.2 (by simp [h0]), mt isElementaryAnalytic_isLiouville (hc.2.2 (by simp [h0]))⟩
private lemma hasDerivAt_moment_sum (j : ℕ) (I : ℕ → ℂ → ℂ) {t : ℂ}
    (hd : ∀ r ∈ Finset.range (j + 1), HasDerivAt (I (r + 1)) (I r t) t) :
    HasDerivAt (fun w => ∑ r ∈ Finset.range (j + 1),
      (-1 : ℂ) ^ r * (j.descFactorial r : ℂ) * w ^ (j - r) * I (r + 1) w) (t ^ j * I 0 t) t := by
  let u (r) := (-1 : ℂ) ^ r * (j.descFactorial r : ℂ) * t ^ (j - r) * I r t
  refine (HasDerivAt.fun_sum fun r hr => ?_).congr_deriv
    ((Finset.sum_range_sub' u (j + 1)).trans (by simp [u]))
  have hp := (hasDerivAt_pow (j - r) t).const_mul ((-1 : ℂ) ^ r * j.descFactorial r)
  exact (hp.mul (hd r hr)).congr_deriv (by
    rw [show j - r - 1 = j - (r + 1) by omega]
    simp [u, Nat.descFactorial_succ, pow_succ (-1 : ℂ)]; ring)
open Finset in
/-- Equivalence of Picard, iterated-integral, and moment elementarity for `y' = a(t) + c y`. -/
theorem linear_const_coeff_stability {a : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    {φ I M : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq (fun p => a p.1 + c * p.2) φ)
    (hI0 : I 0 =ᶠ[𝓝 0] a)
    (hI : ∀ m : ℕ, I (m + 1) 0 = 0 ∧ ∀ᶠ t in 𝓝 0, HasDerivAt (I (m + 1)) (I m t) t)
    (hM : ∀ j : ℕ, M j 0 = 0 ∧ ∀ᶠ t in 𝓝 0, HasDerivAt (M j) (t ^ j * a t) t) :
    (∀ k : ℕ, φ k =ᶠ[𝓝 0] fun t => ∑ j ∈ Finset.range k, c ^ j * I (j + 1) t) ∧
    (((∀ k, IsElementaryAt (φ k) 0) ↔ (∀ m ≥ 1, IsElementaryAt (I m) 0)) ∧
     ((∀ m ≥ 1, IsElementaryAt (I m) 0) ↔ (∀ j, IsElementaryAt (M j) 0))) ∧
    (((∀ k, IsLiouvilleAt (φ k) 0) ↔ (∀ m ≥ 1, IsLiouvilleAt (I m) 0)) ∧
     ((∀ m ≥ 1, IsLiouvilleAt (I m) 0) ↔ (∀ j, IsLiouvilleAt (M j) 0))) := by
  have hφI (k) : φ k =ᶠ[𝓝 0] fun t => ∑ j ∈ Finset.range k, c ^ j * I (j + 1) t := by
    induction k with
    | zero => simpa using hφ.1
    | succ k ih =>
      refine eventuallyEq_of_hasDerivAt_eq ((hφ.2 k).1.trans (by simp [(hI _).1])) (hφ.2 k).2 ?_
      filter_upwards [ih, hI0, (eventually_all_finset _).mpr fun j _ => (hI j).2] with t ht h0 hd
      exact (HasDerivAt.fun_sum fun j hj => (hd j hj).const_mul (c ^ j)).congr_deriv (by
        simp only [sum_range_succ', pow_zero, one_mul, h0, ht, mul_sum, pow_succ',
          mul_assoc, add_comm])
  have hIφ (j) : I (j + 1) =ᶠ[𝓝 0] fun t => (c ^ j)⁻¹ * (φ (j + 1) t - φ j t) := by
    filter_upwards [hφI (j + 1), hφI j] with t h1 h2
    rw [h1, h2, sum_range_succ, add_sub_cancel_left, inv_mul_cancel_left₀ (pow_ne_zero j hc)]
  have hIM (m) : I (m + 1) =ᶠ[𝓝 0] fun t => (m.factorial : ℂ)⁻¹ *
      ∑ r ∈ Finset.range (m + 1), (m.choose r : ℂ) * (-1 : ℂ) ^ r * t ^ (m - r) * M r t := by
    induction m with
    | zero =>
      exact eventuallyEq_of_hasDerivAt_eq ((hI 0).1.trans (by simp [(hM 0).1]))
        (by filter_upwards [(hI 0).2, hI0] with t hd h0; rwa [h0] at hd)
        (by filter_upwards [(hM 0).2] with t hd; simpa using hd)
    | succ m ih =>
      refine eventuallyEq_of_hasDerivAt_eq ((hI (m + 1)).1.trans (by simp [(hM _).1])) (hI _).2 ?_
      filter_upwards [ih, (eventually_all_finset (Finset.range (m + 2))).mpr fun r _ => (hM r).2]
        with t hi hd
      let cm (r) : ℂ := ((m + 1).choose r : ℂ) * (-1 : ℂ) ^ r
      have htm (r) (hr : r ∈ Finset.range (m + 2)) :
          HasDerivAt (fun w => cm r * w ^ (m + 1 - r) * M r w)
            (cm r * ((m + 1 - r : ℕ) * t ^ (m - r)) * M r t + cm r * (t ^ (m + 1) * a t)) t := by
        have hp : HasDerivAt (fun w : ℂ => w ^ (m + 1 - r))
            (((m + 1 - r : ℕ) : ℂ) * t ^ (m - r)) t := by
          simpa only [show m + 1 - r - 1 = m - r by omega] using hasDerivAt_pow (m + 1 - r) t
        have hx : t ^ (m + 1 - r) * t ^ r = t ^ (m + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by have := mem_range.mp hr; omega)]
        exact ((hp.const_mul _).mul (hd r hr)).congr_deriv (by linear_combination cm r * a t * hx)
      refine ((HasDerivAt.fun_sum htm).const_mul _).congr_deriv ?_
      have hb : ∑ r ∈ Finset.range (m + 2), cm r = 0 := by
        simpa [cm, mul_comm] using (add_pow (-1 : ℂ) 1 (m + 1)).symm
      rw [sum_add_distrib, ← sum_mul, hb, zero_mul, add_zero, sum_range_succ, Nat.sub_self,
        Nat.cast_zero, zero_mul, mul_zero, zero_mul, add_zero, hi, Nat.factorial_succ, Nat.cast_mul,
        mul_inv, mul_comm ((m + 1 : ℕ) : ℂ)⁻¹, mul_assoc, mul_sum]
      refine congrArg (_ * ·) (sum_congr rfl fun r hr => ?_)
      have := mem_range.mp hr
      have hch : ((m + 1).choose r : ℂ) * (m + 1 - r : ℕ) = (m + 1 : ℕ) * m.choose r := by
        have h := (Nat.choose_mul (n := m + 1) (k := m) (s := r) (by omega)).symm
        rw [show m + 1 - r = (m - r) + 1 by omega, Nat.choose_succ_self_right,
          Nat.choose_succ_self_right, show m - r + 1 = m + 1 - r by omega] at h
        exact_mod_cast h
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.succ_ne_zero
      dsimp only [cm]; linear_combination ((-1 : ℂ) ^ r * t ^ (m - r) * M r t) *
        (((m + 1 : ℕ) : ℂ)⁻¹ * hch + inv_mul_cancel_left₀ hm1 (m.choose r))
  have hMI (j) : M j =ᶠ[𝓝 0] fun t => ∑ r ∈ Finset.range (j + 1),
      (-1 : ℂ) ^ r * (j.descFactorial r : ℂ) * t ^ (j - r) * I (r + 1) t :=
    eventuallyEq_of_hasDerivAt_eq ((hM j).1.trans (by simp [(hI _).1])) (hM j).2 <| by
      filter_upwards [hI0, (eventually_all_finset _).mpr fun r _ => (hI r).2] with t h0 hd
      exact h0 ▸ hasDerivAt_moment_sum j I hd
  have hcl (P : (ℂ → ℂ) → Prop) (hcg : ∀ {f g}, P f → f =ᶠ[𝓝 0] g → P g)
      (hsb : ∀ {f g}, P f → P g → P (fun t => f t - g t))
      (hpm : ∀ b (d : ℕ) {f}, P f → P (fun t => b * t ^ d * f t))
      (hsm : ∀ n (f : ℕ → ℂ → ℂ), (∀ r ∈ Finset.range n, P (f r)) →
        P (fun t => ∑ r ∈ Finset.range n, f r t)) :
      ((∀ k, P (φ k)) ↔ ∀ m ≥ 1, P (I m)) ∧ ((∀ m ≥ 1, P (I m)) ↔ ∀ j, P (M j)) := by
    have hcm (b) {f} (hf : P f) : P (fun t => b * f t) := by simpa using hpm b 0 hf
    refine ⟨⟨fun h m hm => ?_,
        fun h k => hcg (hsm k _ fun j _ => hcm _ (h _ j.succ_pos)) (hφI k).symm⟩,
      ⟨fun h j => hcg (hsm _ _ fun r _ => hpm _ _ (h _ r.succ_pos)) (hMI j).symm,
        fun h m hm => ?_⟩⟩ <;> obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    · exact hcg (hcm _ (hsb (h (j + 1)) (h j))) (hIφ j).symm
    · exact hcg (hcm _ (hsm _ _ fun r _ => hpm _ _ (h r))) (hIM j).symm
  have hp0 (b : ℂ) (d : ℕ) : IsElementaryAt (fun t => b * t ^ d) 0 :=
    (IsElementaryAt.const b 0).mul ((IsElementaryAt.id 0).pow d)
  exact ⟨hφI, hcl (IsElementaryAt · 0) (·.congr) (·.sub) (fun b d _ => (hp0 b d).mul)
      (fun _ _ => .finset_sum _ _ 0), hcl (IsLiouvilleAt · 0) isLiouvilleAt_congr isLiouvilleAt_sub
      (fun b d _ => isLiouvilleAt_mul (isElementaryAt_isLiouvilleAt (hp0 b d)))
      (fun _ _ => isLiouvilleAt_finset_sum _ _)⟩
private lemma exists_pow_not_risch {S P : ℂ[X]} (hS : 1 ≤ S.natDegree) (hP : P ≠ 0) :
    ∃ j : ℕ, ¬ ∃ R : ℂ[X], X ^ j * P = derivative R + S * R := by
  have hS0 : S ≠ 0 := by rintro rfl; simp at hS
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_contra hall; push Not at hall; obtain ⟨R₀, hR₀⟩ := hall 0; rw [pow_zero, one_mul] at hR₀
    have hR0 : R₀ ≠ 0 := fun h => hP (by simpa [h] using hR₀)
    have hlt : R₀.natDegree < n := by
      rw [← hn, hR₀, add_comm, natDegree_add_eq_left_of_natDegree_lt
        (by rw [natDegree_mul hS0 hR0]; have := natDegree_derivative_le R₀; omega),
        natDegree_mul hS0 hR0]; omega
    obtain ⟨k, hk⟩ := ih _ hlt hR0 rfl; obtain ⟨Rk, hRk⟩ := hall (k + 1)
    let U := Rk - X ^ (k + 1) * R₀; let c : ℂ := -((k : ℂ) + 1)⁻¹
    refine hk ⟨C c * U, ?_⟩
    have hd : derivative U + S * U = -C ((k : ℂ) + 1) * (X ^ k * R₀) := by
      simp only [U, derivative_sub, derivative_mul, derivative_X_pow, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one]; linear_combination -hRk + X ^ (k + 1) * hR₀
    have hc : C c * C ((k : ℂ) + 1) = -1 := by
      rw [← C_mul, show c * ((k : ℂ) + 1) = -1 by
        dsimp [c]; rw [neg_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero k)], C_neg, C_1]
    rw [derivative_C_mul, mul_left_comm S, ← mul_add, hd, neg_mul, mul_neg, ← mul_assoc, hc]; ring
private def HasLD (z₀ : ℂ) {β : Type*} (du : β → MeroGerm z₀) (s : Finset β)
    (K : Subfield (MeroGerm z₀)) : Prop :=
  ∀ v ∈ K, v ≠ 0 → ∀ t ∈ ratSubfield z₀, meroDeriv z₀ v / v = t → ∃ (m : β → ℤ) (w : MeroGerm z₀),
    w ∈ ratSubfield z₀ ∧ w ≠ 0 ∧ t = meroDeriv z₀ w / w + ∑ l ∈ s, (m l : MeroGerm z₀) * du l
open Finset in
private lemma exp_tower_step (z₀ : ℂ) {β : Type*} [DecidableEq β] (B : Finset β)
    (θ du : β → MeroGerm z₀)
    (hθ : ∀ l, θ l ≠ 0 ∧ du l ∈ ratSubfield z₀ ∧ meroDeriv z₀ (θ l) = du l * θ l) :
    let Ind (s : Finset β) := ∀ (m : β → ℤ) {w}, w ∈ ratSubfield z₀ → w ≠ 0 →
      meroDeriv z₀ w / w = ∑ l ∈ s, (m l : MeroGerm z₀) * du l → ∀ l ∈ s, m l = 0
    ∀ {a}, a ∉ B → Ind (insert a B) → ∃ K, ratSubfield z₀ ≤ K ∧ (∀ l ∈ B, θ l ∈ K) ∧
      MStep z₀ K (θ a) (du a) ∧ HasLD z₀ du (insert a B) (adjSub K (θ a)) ∧
      ∀ {ι : Type*} (sf : Finset ι) {S a₀}, S ∈ ratSubfield z₀ → a₀ ∈ ratSubfield z₀ →
        ∀ c : ι → MeroGerm z₀, (∀ i ∈ sf, c i ∈ ratSubfield z₀) →
        ∀ ev : ι → β → ℤ, (∀ i ∈ sf, ∃ l ∈ B, ev i l ≠ 0) →
        ∀ q ∈ K, meroDeriv z₀ q + S * q = a₀ + ∑ i ∈ sf, c i * ∏ l ∈ B, θ l ^ ev i l →
        ∃ q₀ ∈ ratSubfield z₀, meroDeriv z₀ q₀ + S * q₀ = a₀ := by
  intro Ind
  have hsm {s : Finset β} {x} (hx : x ∉ s) (m : β → ℤ) (v : ℤ) : ∑ l ∈ insert x s,
      ((if l = x then v else m l : ℤ) : MeroGerm z₀) * du l =
        (v : MeroGerm z₀) * du x + ∑ l ∈ s, (m l : MeroGerm z₀) * du l := by
    rw [sum_insert hx, if_pos rfl]
    exact congrArg (_ + ·) (sum_congr rfl fun _ hl => by
      rw [if_neg (ne_of_mem_of_not_mem hl hx)])
  have hmk {s x} (hx : x ∉ s) {K} (h0K : ratSubfield z₀ ≤ K) (hKd : IsDiffSubfield (meroDeriv z₀) K)
      (hld : HasLD z₀ du s K) (hi : Ind (insert x s)) :
      MStep z₀ K (θ x) (du x) ∧ HasLD z₀ du (insert x s) (adjSub K (θ x)) := by
    obtain ⟨h0, hdu, hd⟩ := hθ x
    have hE : MStep z₀ K (θ x) (du x) := .mk' h0K hKd (h0K hdu) h0 hd fun n hn ⟨y, hy, hy0, he⟩ =>
      let ⟨m, w, hw, hw0, hw'⟩ := hld y hy hy0 _ (mul_mem (natCast_mem _ n) hdu) he
      absurd (hi (fun k => if k = x then n else -m k) hw hw0 (by
        rw [hsm hx]; simp only [Int.cast_neg, Int.cast_natCast, neg_mul, sum_neg_distrib]
        linear_combination -hw') x (mem_insert_self x s)) (by simp; omega)
    refine ⟨hE, fun v hv hv0 t ht he => ?_⟩
    obtain ⟨k, w₁, hw₁, hw₁0, he₁⟩ := hE.2.logDeriv hv hv0 (h0K ht) he
    obtain ⟨m, w, hw, hw0, he₂⟩ := hld w₁ hw₁ hw₁0 _
      (sub_mem ht (mul_mem (intCast_mem _ k) hdu)) (by linear_combination -he₁)
    exact ⟨fun l => if l = x then k else m l, w, hw, hw0, by rw [hsm hx]; linear_combination he₂⟩
  induction B using Finset.induction_on with
  | empty => exact fun ha hi =>
    let ⟨hE, hld⟩ := hmk ha le_rfl (ratSubfield_isDiffSubfield z₀)
      (fun v hv hv0 _ _ he => ⟨0, v, hv, hv0, by simp [he]⟩) hi
    ⟨_, le_rfl, by simp, hE, hld, fun _ _ _ _ _ _ _ _ hev q hq ho => ⟨q, hq, by
      rwa [sum_eq_zero fun i hi => (notMem_empty _ (hev i hi).choose_spec.1).elim, add_zero] at ho⟩⟩
  | insert b B hb ih =>
    intro a ha hi
    obtain ⟨K, h0K, hθK, hEb, hldb, hzm⟩ := ih hb fun m {w} hw hw0 he l hl => by
      simpa [if_neg (ne_of_mem_of_not_mem hl ha)] using hi (fun k => if k = a then 0 else m k)
        hw hw0 (by rw [hsm ha, Int.cast_zero, zero_mul, zero_add]; exact he) l
        (mem_insert_of_mem hl)
    obtain ⟨hEa, hlda⟩ := hmk ha hEb.le hEb.2.diff hldb hi
    refine ⟨_, hEb.le, fun l hl => (mem_insert.mp hl).elim (· ▸ mem_adjSub)
      fun h => adjSub_le (hθK l h), hEa, hlda, fun sf S a₀ hS ha₀ c hc ev hev q hq ho => ?_⟩
    let g (i) := c i * ∏ l ∈ B, θ l ^ ev i l
    have hg {i} (hi : i ∈ sf) : g i ∈ K :=
      mul_mem (h0K (hc i hi)) (prod_mem fun l hl => zpow_mem (hθK l hl) _)
    classical
    have hsp : a₀ + ∑ i ∈ sf, c i * ∏ l ∈ insert b B, θ l ^ ev i l =
        (a₀ + ∑ i ∈ sf with ev i b = 0, g i) + ∑ i ∈ sf with ev i b ≠ 0, g i * θ b ^ ev i b := by
      have ht (i) : c i * ∏ l ∈ insert b B, θ l ^ ev i l = g i * θ b ^ ev i b := by
        rw [prod_insert hb]; dsimp only [g]; ring
      simp_rw [ht]; rw [add_assoc, ← sum_filter_add_sum_filter_not sf (ev · b = 0)]
      exact congrArg (a₀ + ·) (congrArg (· + _) (sum_congr rfl fun i hi => by
        rw [(mem_filter.mp hi).2, zpow_zero, mul_one]))
    obtain ⟨q₁, hq₁, he₁⟩ := hEb.2.zero_mode _ (h0K hS)
      (add_mem (h0K ha₀) (sum_mem fun _ hi => hg (mem_of_mem_filter _ hi))) g
      (fun _ hi => hg (mem_of_mem_filter _ hi)) (ev · b)
      (fun _ hi => (mem_filter.mp hi).2) hq (hsp ▸ ho)
    exact hzm _ hS ha₀ c (fun _ hi => hc _ (mem_of_mem_filter _ hi)) ev (fun i hi =>
      let ⟨l, hl, hne⟩ := hev i (mem_of_mem_filter i hi)
      ⟨l, (mem_insert.mp hl).resolve_left fun e => hne (e ▸ (mem_filter.mp hi).2), hne⟩) q₁ hq₁ he₁
private noncomputable def intPolyExp (α : ℂ) (R : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (R.natDegree + 1), C ((-1 : ℂ) ^ k * α⁻¹ ^ (k + 1)) * (derivative^[k] R)
open Finset in
private lemma derivative_intPolyExp {α : ℂ} (hα : α ≠ 0) (R : ℂ[X]) :
    derivative (intPolyExp α R) + C α * intPolyExp α R = R := by
  let u (k) := C ((-1 : ℂ) ^ k * α⁻¹ ^ k) * derivative^[k] R
  refine Eq.trans ?_ ((Finset.sum_range_sub' u (R.natDegree + 1)).trans
    (by simp [u, iterate_derivative_eq_zero (Nat.lt_succ_self _)]))
  simp only [intPolyExp, derivative_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [u, derivative_C_mul, ← mul_assoc, ← C_mul, Function.iterate_succ_apply',
    pow_succ (-1 : ℂ), pow_succ α⁻¹, mul_neg, mul_one]
  rw [show C (-(-1 : ℂ) ^ k * α⁻¹ ^ k * α⁻¹) = -C ((-1 : ℂ) ^ k * α⁻¹ ^ k * α⁻¹) by
      rw [← C_neg]; congr 1; ring,
    show α * (-1 : ℂ) ^ k * α⁻¹ ^ k * α⁻¹ = (-1 : ℂ) ^ k * α⁻¹ ^ k by field_simp [hα]]; ring
open Finset in
/-- Multi-term exponential-polynomial linear ODEs stay elementary iff every `deg Q_i ≤ 1`. -/
theorem linear_exp_poly_classification {c : ℂ} (hc : c ≠ 0) {r : ℕ} (P₀ : ℂ[X])
    (P Q : Fin r → ℂ[X]) (hP : ∀ i, P i ≠ 0) (hQ0 : ∀ i, eval 0 (Q i) = 0)
    (hQinj : Function.Injective Q) {φ : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq
      (fun p => eval p.1 P₀ + (∑ i : Fin r, eval p.1 (P i) * exp (eval p.1 (Q i))) +
        c * p.2) φ) :
    let cond := ∀ i : Fin r, (Q i).natDegree ≤ 1
    ((∀ k, IsElementaryAt (φ k) 0) ↔ cond) ∧
    ((∀ k, IsElementaryAnalytic (φ k)) ↔ cond) ∧
    ((∀ k, IsLiouvilleElementary (φ k)) ↔ cond) ∧
    ((∀ k, IsLiouvilleAt (φ k) 0) ↔ cond) ∧
    (¬ cond → ∃ n ≥ 1, ∀ m ≥ n, ¬ IsLiouvilleElementary (φ m)) := by
  intro cond; let a (t : ℂ) : ℂ := eval t P₀ + ∑ i, eval t (P i) * exp (eval t (Q i))
  have ha (z) : IsElementaryAt a z := (IsElementaryAt.poly P₀ z).add <| .finset_sum _ _ z fun i _ =>
    (IsElementaryAt.poly (P i) z).mul ((IsElementaryAt.poly (Q i) z).cexp)
  have hsuff (hcd : cond) (k) : IsElementaryAt (φ k) 0 := by
    let α (i) := (Q i).coeff 1
    let ip (β : ℂ) (R : ℂ[X]) := if β = 0 then intPoly R else intPolyExp β R
    have hip (β R) : derivative (ip β R) + C β * ip β R = R := by
      by_cases h : β = 0 <;> simp [ip, h, derivative_intPoly, derivative_intPolyExp]
    have hQe (i) : Q i = C (α i) * X := by
      ext (_ | _ | m); exacts [by simpa [coeff_zero_eq_eval_zero] using hQ0 i, by simp [α],
        by simp [coeff_eq_zero_of_natDegree_lt ((hcd i).trans_lt (by omega : 1 < m + 2))]]
    have hrep (j) : ∃ (R0 : ℂ[X]) (Ri : Fin r → ℂ[X]),
        φ j =ᶠ[𝓝 0] fun t => eval t R0 + ∑ i, eval t (Ri i) * exp (α i * t) := by
      induction j with
      | zero => exact ⟨0, 0, hφ.1.trans (Eventually.of_forall fun _ => by simp)⟩
      | succ j ih =>
        obtain ⟨R0, Ri, hj⟩ := ih; let B (i) := ip (α i) (P i + C c * Ri i)
        let S0 := intPoly (P₀ + C c * R0) - C (∑ i, eval 0 (B i))
        refine ⟨S0, B, eventuallyEq_of_hasDerivAt_eq ((hφ.2 j).1.trans
          (by rw [eval_sub, intPoly_eval_zero, eval_C]; simp)) (hφ.2 j).2 (hj.mono fun t ht => ?_)⟩
        have hBd (i) (_ : i ∈ Finset.univ) : HasDerivAt (fun w => eval w (B i) * exp (α i * w))
            (eval t (P i + C c * Ri i) * exp (α i * t)) t :=
          (((B i).hasDerivAt t).mul (((hasDerivAt_id t).const_mul (α i)).cexp)).congr_deriv <| by
            have h := congrArg (eval t) (hip (α i) (P i + C c * Ri i))
            rw [eval_add, eval_mul, eval_C] at h; dsimp [id]; rw [← h]; ring
        exact ((by simpa [S0, derivative_intPoly] using S0.hasDerivAt t :
          HasDerivAt _ (eval t (P₀ + C c * R0)) t).add (.fun_sum hBd)).congr_deriv (by
            simp only [ht, hQe, eval_add, eval_mul, eval_C, eval_X, add_mul, mul_add,
              sum_add_distrib, mul_sum, mul_assoc]; ring)
    obtain ⟨R0, Ri, hk⟩ := hrep k
    exact ((IsElementaryAt.poly R0 0).add (.finset_sum _ _ 0 fun i _ =>
      (IsElementaryAt.poly (Ri i) 0).mul (.exp_mul _ 0))).congr hk.symm
  have hnec (hnc : ¬ cond) : ∃ n ≥ 1, ∀ m ≥ n, ¬ IsLiouvilleElementary (φ m) := by
    classical
    dsimp only [cond] at hnc; push Not at hnc; obtain ⟨i₀, hi₀⟩ := hnc
    have hdQ : 1 ≤ (derivative (Q i₀)).natDegree := by have := natDegree_derivative (Q i₀); omega
    obtain ⟨j₀, hj₀⟩ := exists_pow_not_risch hdQ (hP i₀)
    refine ⟨j₀ + 1, j₀.succ_pos, const_linear_irrev hc ha hφ
      fun ⟨h, hq, U, hUo, hUc, h0U, hhan, z₁, hz₁U, hz₁L⟩ => ?_⟩
    let ψ : ℕ → ℂ → ℂ := Nat.rec h fun _ g z => c⁻¹ * (deriv g z - a z)
    have hψ (d) (hd : d ≤ j₀ + 1) :
        AnalyticOnNhd ℂ (ψ d) U ∧ IsLiouvilleAt (ψ d) z₁ ∧ ψ d =ᶠ[𝓝 0] φ (j₀ + 1 - d) := by
      induction d with
      | zero => exact ⟨hhan, hz₁L, hq⟩
      | succ d ih =>
        obtain ⟨han, hL, he⟩ := ih (by omega)
        refine ⟨fun z hz => analyticAt_const.fun_mul ((han.deriv z hz).fun_sub (ha z).analyticAt),
          isLiouvilleAt_mul (isLiouvilleAt_const _ _) (isLiouvilleAt_sub (isLiouvilleAt_deriv hL)
            (isElementaryAt_isLiouvilleAt (ha z₁))), ?_⟩
        rw [show j₀ + 1 - d = (j₀ - d) + 1 by omega] at he
        filter_upwards [he.deriv, (hφ.2 (j₀ - d)).2] with t h1 h2
        change c⁻¹ * (deriv (ψ d) t - a t) = _
        rw [Nat.add_sub_add_right, h1, h2.deriv, add_sub_cancel_left, inv_mul_cancel_left₀ hc]
    have hψd (d) (hd : d ≤ j₀) {t} (ht : t ∈ U) : HasDerivAt (ψ d) (a t + c * ψ (d + 1) t) t :=
      ((hψ d (by omega)).1 t ht).differentiableAt.hasDerivAt.congr_deriv
        (by change _ = a t + c * (c⁻¹ * _); rw [mul_inv_cancel_left₀ hc]; ring)
    have hψ0 : ψ (j₀ + 1) =ᶠ[𝓝 0] fun _ => 0 := (hψ _ le_rfl).2.2.trans (by simpa using hφ.1)
    let I : ℕ → ℂ → ℂ | 0 => a | m + 1 => fun z => (c ^ m)⁻¹ * (ψ (j₀ - m) z - ψ (j₀ + 1 - m) z)
    have hId (m) (hm : m ≤ j₀) : ∀ᶠ t in 𝓝 0, HasDerivAt (I (m + 1)) (I m t) t := by
      filter_upwards [hUo.mem_nhds h0U, hψ0.deriv, hψ0] with t ht hd0 h0
      cases m with
      | zero =>
        exact (((hψd j₀ le_rfl ht).sub
          ((hψ _ le_rfl).1 t ht).differentiableAt.hasDerivAt).const_mul (c ^ 0)⁻¹).congr_deriv
          (by simp [I, hd0, h0])
      | succ m =>
        exact (((hψd _ (by omega) ht).sub (hψd _ (by omega) ht)).const_mul
          (c ^ (m + 1))⁻¹).congr_deriv (by
            simp only [I, show j₀ - (m + 1) + 1 = j₀ - m by omega,
              show j₀ + 1 - (m + 1) + 1 = j₀ + 1 - m by omega, pow_succ', mul_inv]
            field_simp [hc]; ring)
    let mf (m) (z : ℂ) := (-1 : ℂ) ^ m * (j₀.descFactorial m : ℂ) * z ^ (j₀ - m)
    have hmfe (m z) : IsElementaryAt (mf m) z := ((IsElementaryAt.id z).pow _).cmul _
    refine not_liouville_of_deriv (g' := fun x => x ^ j₀ * a x)
      (fun z _ => (analyticAt_id.fun_pow j₀).fun_mul (ha z).analyticAt)
      (((eventually_all_finset (Finset.range (j₀ + 1))).mpr fun m hm =>
        hId m (by have := mem_range.mp hm; omega)).mono fun _ => hasDerivAt_moment_sum j₀ I)
      (fun z₀ => ?_) ⟨fun z => ∑ m ∈ Finset.range (j₀ + 1), mf m z * I (m + 1) z, .rfl, U, hUo,
        hUc, h0U, fun z hz => by
          rw [show (fun w => ∑ m ∈ Finset.range (j₀ + 1), mf m w * I (m + 1) w) =
            ∑ m ∈ Finset.range (j₀ + 1), fun w => mf m w * I (m + 1) w by ext; simp]
          exact analyticAt_sum _ fun m hm => by
            have := mem_range.mp hm; exact (hmfe m z).analyticAt.fun_mul
              (analyticAt_const.fun_mul (((hψ _ (by omega)).1 z hz).fun_sub
                ((hψ _ (by omega)).1 z hz))),
        z₁, hz₁U, isLiouvilleAt_finset_sum _ _ fun m hm => by
          have := mem_range.mp hm; exact isLiouvilleAt_mul
            (isElementaryAt_isLiouvilleAt (hmfe m z₁)) (isLiouvilleAt_mul (isLiouvilleAt_const _ _)
              (isLiouvilleAt_sub (hψ _ (by omega)).2.1 (hψ _ (by omega)).2.1))⟩
    have hli0 : LinearIndepOn ℚ Q {i₀} := .singleton (by rintro h0; simp [h0] at hi₀)
    let Bs := hli0.extend (Set.subset_univ {i₀})
    let a₀ : Bs := ⟨i₀, hli0.subset_extend (Set.subset_univ _) rfl⟩
    let B₀ : Finset Bs := Finset.univ.erase a₀
    have hli := Fintype.linearIndependent_iff.mp (hli0.linearIndepOn_extend (Set.subset_univ _))
    have hqex (i : Fin r) : ∃ q : Bs → ℚ, ∑ l : Bs, q l • Q l = Q i := by
      have hr : Q '' Bs = Set.range fun l : Bs => Q l := by ext; simp
      obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (hr ▸ hli0.image_subset_span_image_extend (Set.subset_univ _) ⟨i, trivial, rfl⟩)
      exact ⟨f, by simpa [Finsupp.sum_fintype] using hf⟩
    choose q hq using hqex
    have hqi₀ (l : Bs) : q i₀ l = if l = a₀ then 1 else 0 := sub_eq_zero.mp <|
      hli (fun k => q i₀ k - if k = a₀ then 1 else 0)
        (by simp only [sub_smul, sum_sub_distrib]; rw [hq i₀]; simp [a₀]) l
    let N : ℕ := ∏ p : Fin r × Bs, (q p.1 p.2).den
    have hN0' : N ≠ 0 := prod_ne_zero_iff.mpr fun p _ => (q p.1 p.2).den_nz
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0'
    let z (i) (l : Bs) : ℤ := ((N : ℚ) * q i l).num
    have hspan (i) : (N : ℚ) • Q i = ∑ l : Bs, (z i l : ℚ) • Q l := by
      have hz (l) : (z i l : ℚ) = N * q i l := by
        obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun p : Fin r × Bs => (q p.1 p.2).den)
          (Finset.mem_univ (i, l))
        have he : (N : ℚ) * q i l = ((k * (q i l).num : ℤ) : ℚ) := by
          rw [show N = _ from hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring
        dsimp only [z]; rw [he, Rat.num_intCast]
      simp_rw [hz, mul_smul, ← smul_sum, hq]
    have hzi₀ (l : Bs) : z i₀ l = if l = a₀ then (N : ℤ) else 0 := by
      rcases eq_or_ne l a₀ with rfl | h
      · simp [z, hqi₀ a₀]
      · simp [z, hqi₀ l, h]
    have hqs (u : ℚ) (R : ℂ[X]) : u • R = C (u : ℂ) * R := by ext; simp [Rat.smul_def]
    let dB (l : Bs) := C (N : ℂ)⁻¹ * derivative (Q l)
    let E (l : Bs) (w) := exp (eval w (C (N : ℂ)⁻¹ * Q l))
    let duM (l) := toMero z₀ (fun w => eval w (dB l))
    have hEg (l) : toMero z₀ (E l) ≠ 0 ∧ duM l ∈ ratSubfield z₀ ∧
        meroDeriv z₀ (toMero z₀ (E l)) = duM l * toMero z₀ (E l) := by
      simpa only [duM, dB, derivative_C_mul] using exp_poly_germ z₀ (C (N : ℂ)⁻¹ * Q l)
    have hins : insert a₀ B₀ = Finset.univ := insert_erase (Finset.mem_univ a₀)
    obtain ⟨Kt, h0Kt, hθKt, hE₀, _, hzm⟩ := exp_tower_step z₀ B₀ (fun l => toMero z₀ (E l)) duM hEg
      (notMem_erase a₀ _) fun m {w} hw hw0 he l _ => by
        by_contra hml; rw [hins] at he
        have hne : ∑ k : Bs, C (m k : ℂ) * derivative (Q k) ≠ 0 := fun h0 => hml <|
          Int.cast_injective (α := ℚ) <| hli (m ·) (by
            have hd : derivative (∑ k : Bs, C (m k : ℂ) * Q k) = 0 := by
              simpa only [derivative_sum, derivative_C_mul] using h0
            have hC := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hd)
            have he0 : (∑ k : Bs, C (m k : ℂ) * Q k).coeff 0 = 0 := by
              simp [coeff_zero_eq_eval_zero, eval_finsetSum, hQ0]
            rw [he0, C_0] at hC; simpa only [hqs, Rat.cast_intCast] using hC) l
        refine rat_no_logDeriv_poly z₀ (S := ∑ k : Bs, C (m k : ℂ) * dB k) (fun h0 => hne <|
          mul_left_cancel₀ (C_ne_zero.mpr (inv_ne_zero hN0)) (by
            simpa only [dB, mul_sum, mul_left_comm, mul_zero] using h0))
          ⟨w, hw, hw0, he.trans <| by
            change _ = evalMero z₀ _; simp [map_sum, map_mul]; rfl⟩
    let cP (i) := toMero z₀ (fun w => eval w (X ^ j₀ * P i))
    let tK (i) := cP i * ∏ l ∈ B₀, toMero z₀ (E l) ^ z i l
    have htK (i) : tK i ∈ Kt :=
      mul_mem (h0Kt (poly_mem_ratSubfield z₀ _)) (prod_mem fun l hl => zpow_mem (hθKt l hl) _)
    have hxi (i) : toMero z₀ (fun w => exp (eval w (Q i))) =
        (∏ l ∈ B₀, toMero z₀ (E l) ^ z i l) * toMero z₀ (E a₀) ^ z i a₀ := by
      let f (l : Bs) (w) := exp ((z i l : ℂ) * eval w (C (N : ℂ)⁻¹ * Q l))
      have hpr (S : Finset Bs) : AnalyticAt ℂ (fun w => ∏ l ∈ S, f l w) z₀ ∧
          toMero z₀ (fun w => ∏ l ∈ S, f l w) = ∏ l ∈ S, toMero z₀ (E l) ^ z i l := by
        induction S using Finset.induction_on with
        | empty => exact ⟨analyticAt_const, by simp [toMero_one]⟩
        | insert l S hl ih =>
          have ha' : AnalyticAt ℂ (f l) z₀ := aexp (analyticAt_const.fun_mul (poly_analyticAt _ z₀))
          simp only [prod_insert hl]; exact ⟨ha'.fun_mul ih.1, by
            rw [toMero_mul ha' ih.1, toMero_exp_int z₀ (poly_analyticAt _ z₀), ih.2]⟩
      rw [mul_comm, ← prod_insert (f := fun l => toMero z₀ (E l) ^ z i l)
        (notMem_erase a₀ _), hins, ← (hpr _).2]
      refine congrArg (toMero z₀) (funext fun w => ?_); have h1 := congrArg (eval w) (hspan i)
      simp only [f, eval_mul, eval_C, ← exp_sum, hqs, eval_finsetSum, Rat.cast_natCast,
        Rat.cast_intCast] at h1 ⊢
      exact congrArg exp (by
        rw [show eval w (Q i) = (N : ℂ)⁻¹ * (N * eval w (Q i)) by field_simp [hN0], h1, mul_sum]
        exact sum_congr rfl fun _ _ => by ring)
    let Se := Finset.univ.filter fun i : Fin r => z i a₀ = N
    let Sn := Finset.univ.filter fun i : Fin r => z i a₀ ≠ N
    refine hE₀.no_coeff (X ^ j₀ * P₀) Sn (k := N) (by omega) (a := ∑ i ∈ Se, tK i)
      (sum_mem fun i _ => htK i) tK (fun i _ => htK i) (z · a₀) (fun _ h => (mem_filter.mp h).2)
      (by
        have hp (i) := (poly_analyticAt (X ^ j₀ * P i) z₀).fun_mul (aexp (poly_analyticAt (Q i) z₀))
        rw [show (fun x => x ^ j₀ * a x) = fun x => eval x (X ^ j₀ * P₀) +
            ∑ i, eval x (X ^ j₀ * P i) * exp (eval x (Q i)) by
              ext; simp [a, mul_add, mul_sum, mul_assoc],
          toMero_add (poly_analyticAt (X ^ j₀ * P₀) z₀) (by
            rw [show (fun x => ∑ i, eval x (X ^ j₀ * P i) * exp (eval x (Q i))) =
              ∑ i, fun x => eval x (X ^ j₀ * P i) * exp (eval x (Q i)) by ext; simp]
            exact analyticAt_sum Finset.univ fun i _ => hp i),
          toMero_sum z₀ Finset.univ _ fun i _ => hp i]
        refine congrArg (evalMero z₀ (X ^ j₀ * P₀) + ·) ?_
        have htm (i) : toMero z₀ (fun x => eval x (X ^ j₀ * P i) * exp (eval x (Q i))) =
            tK i * toMero z₀ (E a₀) ^ z i a₀ := by
          rw [toMero_mul (poly_analyticAt _ z₀) (aexp (poly_analyticAt _ z₀)), hxi, ← mul_assoc]
        simp_rw [htm]
        rw [← sum_filter_add_sum_filter_not Finset.univ (fun i => z i a₀ = (N : ℤ)), sum_mul]
        exact congrArg₂ (· + ·) (sum_congr (by ext; simp [Se]) fun i hi => by
          rw [(mem_filter.mp hi).2]) (sum_congr (by ext; simp [Sn]) fun _ _ => rfl))
      fun q₁ hq₁ he₁ => ?_
    have haN : ∑ i ∈ Se, tK i = cP i₀ + ∑ i ∈ Se.erase i₀, tK i := by
      rw [← add_sum_erase _ _ (by simp [Se, hzi₀] : i₀ ∈ Se)]
      refine congrArg (· + _) ?_; dsimp only [tK]
      rw [prod_eq_one fun l hl => by rw [hzi₀, if_neg (mem_erase.mp hl).1, zpow_zero], mul_one]
    have hNdu : ((N : ℤ) : MeroGerm z₀) * duM a₀ = evalMero z₀ (derivative (Q i₀)) := by
      rw [Int.cast_natCast, ← map_natCast (evalMero z₀)]; change _ * evalMero z₀ _ = _
      rw [← map_mul]; refine congrArg (evalMero z₀) ?_
      dsimp only [dB]; rw [← map_natCast C, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hN0, C_1, one_mul]
    obtain ⟨q₀, hq₀, he₀⟩ := hzm (Se.erase i₀) (poly_mem_ratSubfield z₀ _)
      (poly_mem_ratSubfield z₀ _) cP (fun _ _ => poly_mem_ratSubfield z₀ _) z (fun i hi => by
        obtain ⟨hne, hzN⟩ := mem_erase.mp hi; by_contra hall; push Not at hall
        have h1 := hspan i; rw [← hins, sum_insert (notMem_erase _ _),
          sum_eq_zero fun l hl => by simp [hall l hl], add_zero,
          (mem_filter.mp hzN).2, Int.cast_natCast] at h1
        exact hne (hQinj (smul_right_injective ℂ[X] (by exact_mod_cast hN0' : (N : ℚ) ≠ 0) h1)))
      q₁ hq₁ (hNdu ▸ haN ▸ he₁)
    obtain ⟨R, hR, _⟩ := rat_risch_poly_ode z₀ hdQ hq₀ he₀; exact hj₀ ⟨R, hR.symm⟩
  have hLd (h : ∀ k, IsLiouvilleElementary (φ k)) : cond := by
    by_contra hnc; obtain ⟨n, _, hn⟩ := hnec hnc; exact hn n le_rfl (h n)
  have hL {g} := @isElementaryAnalytic_isLiouville g
  exact ⟨⟨fun h => hLd fun k => hL (h k).isElementaryAnalytic, hsuff⟩,
    ⟨fun h => hLd fun k => hL (h k), fun d k => (hsuff d k).isElementaryAnalytic⟩,
    ⟨hLd, fun d k => hL (hsuff d k).isElementaryAnalytic⟩,
    ⟨fun h => hLd fun k => isLiouvilleAt_isLiouvilleElementary (h k),
      fun d k => isElementaryAt_isLiouvilleAt (hsuff d k)⟩, hnec⟩
private lemma analyticAt_fsum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) : AnalyticAt ℂ (fun w => ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const (v := (0 : ℂ)))
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (hf a
      (Finset.mem_insert_self a s)).fun_add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma hasDerivAt_log_one_sub_ball {w p z : ℂ} (hz : z ∈ Metric.ball w ‖p - w‖) :
    1 - (z - w) / (p - w) ∈ slitPlane ∧
      HasDerivAt (fun x => log (1 - (x - w) / (p - w))) (z - p)⁻¹ z ∧
      AnalyticAt ℂ (fun x => log (1 - (x - w) / (p - w))) z := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hpw : p - w ≠ 0 := fun h => by simp [h] at hz; linarith [norm_nonneg (z - w)]
  have hs : 1 - (z - w) / (p - w) ∈ slitPlane := mem_slitPlane_iff.mpr <| Or.inl <| by
    have := (re_le_norm _).trans_lt (by rwa [norm_div, div_lt_one (norm_pos_iff.mpr hpw)])
    rw [sub_re, one_re]; linarith
  have hzp : z - p ≠ 0 := fun h => hz.ne (by rw [sub_eq_zero.mp h])
  have hc := (hasDerivAt_log hs).comp z
    ((hasDerivAt_const z (1 : ℂ)).sub (((hasDerivAt_id z).sub_const w).div_const (p - w)))
  exact ⟨hs, hc.congr_deriv (by
      rw [show 1 - (z - w) / (p - w) = -(z - p) / (p - w) by field_simp [hpw]; ring]
      field_simp [hpw, hzp]; ring),
    AnalyticAt.comp (g := log) (f := fun x => 1 - (x - w) / (p - w))
      (IsElementaryAt.log hs).analyticAt
      (analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul analyticAt_const))⟩
private lemma hasDerivAt_log_one_sub_zero {p z : ℂ} (hz : ‖z‖ < ‖p‖) :
    HasDerivAt (fun x => log (1 - x / p)) (z - p)⁻¹ z ∧
      AnalyticAt ℂ (fun x => log (1 - x / p)) z := by
  simpa using (hasDerivAt_log_one_sub_ball (w := 0) (by simpa [Metric.mem_ball] using hz)).2
private lemma mem_rfs {Q : ℂ[X]} (hQ : Q ≠ 0) {p : ℂ} : p ∈ Q.roots.toFinset ↔ eval p Q = 0 := by
  rw [Multiset.mem_toFinset, mem_roots hQ, IsRoot]
private lemma coprime_eval_ne {P Q : ℂ[X]} (h : IsCoprime P Q) {p : ℂ} (hQ : eval p Q = 0) :
    eval p P ≠ 0 := fun hP => let ⟨_, _, e⟩ := h; by simpa [hP, hQ] using congrArg (eval p) e
private lemma rm_dvd {Q : ℂ[X]} (hQ : Q ≠ 0) (p : ℂ) :
    ∃ Q₁, Q = (X - C p) ^ Q.rootMultiplicity p * Q₁ ∧ eval p Q₁ ≠ 0 :=
  let ⟨Q₁, h⟩ := pow_rootMultiplicity_dvd Q p
  ⟨Q₁, h, fun h0 => let ⟨Q₂, h₂⟩ := dvd_iff_isRoot.mpr h0
    ((le_rootMultiplicity_iff hQ).mpr ⟨Q₂, by
      conv_lhs => rw [h, h₂]
      rw [← mul_assoc, ← pow_succ]⟩).not_gt (Nat.lt_succ_self _)⟩
private lemma poly_eq_of_ae {P Q : ℂ[X]} (S : Finset ℂ) (h : ∀ z ∉ S, eval z P = eval z Q) :
    P = Q := by_contra fun hne => by
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ((P - Q).roots.toFinset ∪ S)
  rw [Finset.mem_union, not_or, mem_rfs (sub_ne_zero.mpr hne)] at hz
  exact hz.1 (by simp [h z hz.2])
private lemma elem_tfae {φ : ℕ → ℂ → ℂ} {P : Prop} (h1 : P → ∀ k, IsElementaryAt (φ k) 0)
    (h2 : (∀ k, IsLiouvilleElementary (φ k)) → P) :
    ((∀ k, IsElementaryAt (φ k) 0) ↔ P) ∧ ((∀ k, IsElementaryAnalytic (φ k)) ↔ P) ∧
    ((∀ k, IsLiouvilleElementary (φ k)) ↔ P) ∧ ((∀ k, IsLiouvilleAt (φ k) 0) ↔ P) :=
  ⟨⟨fun h => h2 fun k => isElementaryAnalytic_isLiouville (h k).isElementaryAnalytic, h1⟩,
   ⟨fun h => h2 fun k => isElementaryAnalytic_isLiouville (h k),
     fun p k => (h1 p k).isElementaryAnalytic⟩,
   ⟨h2, fun p k => isElementaryAnalytic_isLiouville (h1 p k).isElementaryAnalytic⟩,
   ⟨fun h => h2 fun k => isLiouvilleAt_isLiouvilleElementary (h k),
     fun p k => isElementaryAt_isLiouvilleAt (h1 p k)⟩⟩
private noncomputable def cRes (z₀ α : ℂ) (g : ℂ → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * (α * circleIntegral (fun u => g (z₀ + α * u)) 0 1)
private lemma cRes_congr {z₀ α : ℂ} {g₁ g₂ : ℂ → ℂ}
    (h : ∀ u : ℂ, ‖u‖ = 1 → g₁ (z₀ + α * u) = g₂ (z₀ + α * u)) :
    cRes z₀ α g₁ = cRes z₀ α g₂ := by
  simp only [cRes, circleIntegral.integral_congr zero_le_one
    fun u hu => h u (mem_sphere_zero_iff_norm.mp hu)]
private lemma cRes_deriv_zero {z₀ α : ℂ} (F g : ℂ → ℂ)
    (hd : ∀ u : ℂ, ‖u‖ = 1 → HasDerivAt F (g (z₀ + α * u)) (z₀ + α * u)) : cRes z₀ α g = 0 := by
  suffices circleIntegral (fun u => α * g (z₀ + α * u)) 0 1 = 0 by
    simp [cRes, ← circleIntegral.integral_const_mul, this]
  exact circleIntegral.integral_eq_zero_of_hasDerivWithinAt zero_le_one fun u hu =>
    (((hd u (mem_sphere_zero_iff_norm.mp hu)).comp u
      (((hasDerivAt_id u).const_mul α).const_add z₀)).congr_deriv (by ring)).hasDerivWithinAt
private lemma cRes_diff_le {z₀ α : ℂ} {g₁ g₂ : ℂ → ℂ}
    (h₁ : ContinuousOn (fun u => g₁ (z₀ + α * u)) (Metric.sphere 0 1))
    (h₂ : ContinuousOn (fun u => g₂ (z₀ + α * u)) (Metric.sphere 0 1)) {B : ℝ}
    (hB : ∀ u : ℂ, ‖u‖ = 1 → ‖g₁ (z₀ + α * u) - g₂ (z₀ + α * u)‖ ≤ B) :
    ‖cRes z₀ α g₁ - cRes z₀ α g₂‖ ≤ ‖α‖ * B := by
  simp only [cRes, ← mul_sub, ← circleIntegral.integral_sub (h₁.circleIntegrable zero_le_one)
    (h₂.circleIntegrable zero_le_one), norm_mul, norm_inv, norm_I, mul_one, norm_ofNat, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun u hu =>
      hB u (mem_sphere_zero_iff_norm.mp hu)) (norm_nonneg α)) (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero])
private lemma cRes_sum_inv {z₀ α : ℂ} (hα : α ≠ 0) (S : Finset ℂ) (c : ℂ → ℂ)
    (hc : ∀ p ∈ S, ‖p - z₀‖ ≠ ‖α‖) :
    cRes z₀ α (fun z => ∑ p ∈ S, c p * (z - p)⁻¹) =
      ∑ p ∈ S, if ‖p - z₀‖ < ‖α‖ then c p else 0 := by
  have hi (p) (hp : p ∈ S) : CircleIntegrable (fun u => c p * (z₀ + α * u - p)⁻¹) 0 1 :=
    (continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub
      continuousOn_const |>.inv₀ fun _ hu h0 => hc p hp
        (by simp [← sub_eq_zero.mp h0, mem_sphere_zero_iff_norm.mp hu]))).circleIntegrable
      zero_le_one
  have hαp := norm_pos_iff.mpr hα
  simp only [cRes, circleIntegral.integral_fun_sum hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_; let a := (p - z₀) / α
  rw [circleIntegral.integral_const_mul, mul_left_comm α, ← circleIntegral.integral_const_mul,
    circleIntegral.integral_congr zero_le_one fun u _ => show α * (z₀ + α * u - p)⁻¹ = (u - a)⁻¹ by
      dsimp [a]; field_simp [hα]; congr 1; ring]
  split_ifs with h
  · rw [circleIntegral.integral_sub_inv_of_mem_ball (by
        simpa [a, norm_div] using (div_lt_one hαp).mpr h), mul_left_comm,
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]), mul_one]
  · have h1 : 1 < ‖a‖ := by
      simpa [a, norm_div] using (one_lt_div hαp).mpr ((not_lt.mp h).lt_of_ne (hc p hp).symm)
    have hd {u} (hu : u ∈ Metric.closedBall 0 1) : DifferentiableAt ℂ (fun w => (w - a)⁻¹) u :=
      (differentiableAt_id.sub_const a).inv fun e =>
        (h1.trans_le (sub_eq_zero.mp e ▸ mem_closedBall_zero_iff.mp hu)).false
    rw [circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one countable_empty
      (fun _ h => (hd h).continuousAt.continuousWithinAt)
      (fun _ h => hd (Metric.ball_subset_closedBall h.1)), mul_zero, mul_zero]
private noncomputable def polyMeroHom (z₀ : ℂ) : ℂ[X] →+* MeroGerm z₀ where
  toFun P := toMero z₀ fun z => eval z P
  map_one' := by simpa using toMero_one z₀
  map_mul' P Q := by simpa [eval_mul] using toMero_mul (poly_analyticAt P z₀) (poly_analyticAt Q z₀)
  map_zero' := by simpa using toMero_zero z₀
  map_add' P Q := by simpa [eval_add] using toMero_add (poly_analyticAt P z₀) (poly_analyticAt Q z₀)
private lemma polyMeroHom_C (z₀ c : ℂ) : polyMeroHom z₀ (C c) = toMero z₀ fun _ => c :=
  toMero_congr (Eventually.of_forall fun _ => eval_C)
private lemma polyMeroHom_ne_zero (z₀ : ℂ) {P : ℂ[X]} (hP : P ≠ 0) : polyMeroHom z₀ P ≠ 0 :=
  toMero_poly_ne_zero z₀ hP
private noncomputable def cM (z₀ : ℂ) : ℂ →+* MeroGerm z₀ := (polyMeroHom z₀).comp C
private lemma cM_apply (z₀ c : ℂ) : cM z₀ c = toMero z₀ fun _ => c := polyMeroHom_C z₀ c
private lemma cM_mem (z₀ c : ℂ) : cM z₀ c ∈ ratSubfield z₀ :=
  cM_apply z₀ c ▸ const_mem_ratSubfield z₀ c
private lemma meroDeriv_cM (z₀ c : ℂ) : meroDeriv z₀ (cM z₀ c) = 0 :=
  (meroDeriv_eq_zero_iff z₀ _).mpr ⟨c, cM_apply z₀ c⟩
private lemma polyMeroHom_X_sub (z₀ p : ℂ) : polyMeroHom z₀ (X - C p) = toMero z₀ fun z => z - p :=
  toMero_congr (Eventually.of_forall fun _ => by simp)
private lemma poly_ev_ne {P : ℂ[X]} {w : ℂ} (h : eval w P ≠ 0) : ∀ᶠ z in 𝓝 w, eval z P ≠ 0 :=
  P.continuous.continuousAt.eventually_ne h
private lemma toMero_rat {w : ℂ} (A B : ℂ[X]) (h : eval w B ≠ 0) :
    toMero w (fun z => eval z A / eval z B) = polyMeroHom w A / polyMeroHom w B :=
  toMero_div (poly_analyticAt A w) (poly_analyticAt B w) h
private lemma rat_div_mem (z₀ : ℂ) (A B : ℂ[X]) :
    polyMeroHom z₀ A / polyMeroHom z₀ B ∈ ratSubfield z₀ :=
  (ratSubfield z₀).div_mem (poly_mem_ratSubfield z₀ A) (poly_mem_ratSubfield z₀ B)
private lemma res_mem_rat (z₀ α p : ℂ) :
    toMero z₀ (fun _ => α) / toMero z₀ (fun z => z - p) ∈ ratSubfield z₀ :=
  polyMeroHom_C z₀ α ▸ polyMeroHom_X_sub z₀ p ▸ rat_div_mem z₀ (C α) (X - C p)
private lemma meroDeriv_log_at {z₀ p : ℂ} {g : ℂ → ℂ} (hp : z₀ ≠ p) (ha : AnalyticAt ℂ g z₀)
    (hd : ∀ᶠ z in 𝓝 z₀, HasDerivAt g (z - p)⁻¹ z) :
    meroDeriv z₀ (toMero z₀ g) = toMero z₀ (fun _ => (1 : ℂ)) / toMero z₀ (fun z => z - p) := by
  rw [meroDeriv_toMero_of_hasDerivAt ha hd, toMero_inv (g := fun z => z - p)
    (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr hp), toMero_one, one_div]
private lemma meroDeriv_log_sum (w : ℂ) (S : Finset ℂ) (hw : w ∉ S) (c : ℂ → ℂ) (l : ℂ → ℂ → ℂ)
    (hl : ∀ p ∈ S, AnalyticAt ℂ (l p) w ∧ ∀ᶠ z in 𝓝 w, HasDerivAt (l p) (z - p)⁻¹ z) :
    AnalyticAt ℂ (fun x => ∑ p ∈ S, c p * l p x) w ∧ meroDeriv w (toMero w fun x =>
      ∑ p ∈ S, c p * l p x) = ∑ p ∈ S, toMero w (fun _ => c p) / toMero w (· - p) :=
  ⟨analyticAt_fsum S fun p h => analyticAt_const.fun_mul (hl p h).1, by
    have hD := meroDeriv_isFieldDeriv w
    rw [toMero_sum w S _ fun p h => analyticAt_const.fun_mul (hl p h).1, hD.map_sum]
    refine Finset.sum_congr rfl fun p h => ?_
    rw [toMero_mul analyticAt_const (hl p h).1, ← cM_apply, hD.2, meroDeriv_cM, zero_mul, zero_add,
      cM_apply, meroDeriv_log_at (fun e : w = p => hw (e ▸ h)) (hl p h).1 (hl p h).2, toMero_one,
      mul_one_div]⟩
private lemma deriv_log_sum_zero {S : Finset ℂ} (h0 : (0 : ℂ) ∉ S) (c : ℂ → ℂ) :
    AnalyticAt ℂ (fun x => ∑ p ∈ S, c p * log (1 - x / p)) 0 ∧ meroDeriv 0 (toMero 0 fun x =>
      ∑ p ∈ S, c p * log (1 - x / p)) = ∑ p ∈ S, toMero 0 (fun _ => c p) / toMero 0 (· - p) :=
  meroDeriv_log_sum 0 S h0 c _ fun _ h =>
    have hp := norm_pos_iff.mpr fun e => h0 (e ▸ h)
    ⟨(hasDerivAt_log_one_sub_zero (by simpa using hp)).2, mem_of_superset
      (Metric.ball_mem_nhds 0 hp) fun _ z => (hasDerivAt_log_one_sub_zero (by simpa using z)).1⟩
private lemma coeff_mul_top {A B : ℂ[X]} {a b : ℕ} (ha : A.natDegree ≤ a) (hb : B.natDegree ≤ b) :
    (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  rw [coeff_mul, Finset.sum_eq_single (a, b) (fun q hq hn => ?_) (by simp)]
  have := Finset.mem_antidiagonal.mp hq
  rcases lt_or_ge a q.1 with h | h; · simp [coeff_eq_zero_of_natDegree_lt (ha.trans_lt h)]
  rcases h.eq_or_lt with rfl | _; · exact (hn (Prod.ext rfl (by omega))).elim
  simp [coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega : b < q.2))]
private lemma rat_coprime_repr (z₀ : ℂ) {r : MeroGerm z₀} (hr : r ∈ ratSubfield z₀) :
    ∃ A B : ℂ[X], B ≠ 0 ∧ IsCoprime A B ∧ r = polyMeroHom z₀ A / polyMeroHom z₀ B := by
  obtain ⟨P, Q, hQ, rfl⟩ := (mem_ratSubfield_iff z₀ r).mp hr; let g := EuclideanDomain.gcd P Q
  obtain ⟨A, hA⟩ : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨B, hB⟩ : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  have hg : g ≠ 0 := fun e => hQ (by rw [hB, e, zero_mul])
  have hB0 : B ≠ 0 := fun e => hQ (by rw [hB, e, mul_zero])
  refine ⟨A, B, hB0, EuclideanDomain.isCoprime_of_dvd (hB0 ∘ And.right) fun _ u _ a b => u ?_, by
    change polyMeroHom z₀ P / polyMeroHom z₀ Q = _
    rw [hA, hB, map_mul, map_mul, mul_div_mul_left _ _ (polyMeroHom_ne_zero z₀ hg)]⟩
  let ⟨w, hw⟩ := EuclideanDomain.dvd_gcd (hA ▸ mul_dvd_mul_left g a) (hB ▸ mul_dvd_mul_left g b)
  exact isUnit_iff_dvd_one.mpr ⟨w, mul_left_cancel₀ hg (by rw [mul_one, ← mul_assoc, ← hw])⟩
private lemma rat_germ_eval_eq {g : ℂ → ℂ} (hga : AnalyticAt ℂ g 0)
    (hr : toMero 0 g ∈ ratSubfield 0) :
    ∃ A B : ℂ[X], IsCoprime A B ∧ eval (0 : ℂ) B ≠ 0 ∧
      g =ᶠ[𝓝 0] fun z => eval z A / eval z B := by
  obtain ⟨A, B, hB, hc, he⟩ := rat_coprime_repr 0 hr
  have hA := poly_analyticAt A 0; have hBa := poly_analyticAt B 0
  have hB0 : eval (0 : ℂ) B ≠ 0 := fun h0 => coprime_eval_ne hc h0 <| by
    simpa [h0] using ((toMero_eq_zero_iff ((hga.fun_mul hBa).fun_sub hA)).mp (by
      rw [toMero_sub (hga.fun_mul hBa) hA, toMero_mul hga hBa, sub_eq_zero, he]
      exact div_mul_cancel₀ _ (polyMeroHom_ne_zero 0 hB))).self_of_nhds.symm
  have hq := hA.fun_div hBa hB0
  exact ⟨A, B, hc, hB0, ((toMero_eq_zero_iff (hga.fun_sub hq)).mp
    (by rw [toMero_sub hga hq, toMero_rat A B hB0, sub_eq_zero, he])).mono fun _ => sub_eq_zero.mp⟩
private lemma rat_deriv_poly_div (z₀ : ℂ) (A B : ℂ[X]) :
    meroDeriv z₀ (polyMeroHom z₀ A / polyMeroHom z₀ B) =
      polyMeroHom z₀ (derivative A * B - A * derivative B) / polyMeroHom z₀ (B ^ 2) := by
  rw [(meroDeriv_isFieldDeriv z₀).map_div, map_sub, map_mul, map_mul, map_pow]
  simp only [polyMeroHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, meroDeriv_poly]
private lemma poly_div_eq_iff (z₀ : ℂ) {A B E F : ℂ[X]} (hB : B ≠ 0) (hF : F ≠ 0) :
    polyMeroHom z₀ A / polyMeroHom z₀ B = polyMeroHom z₀ E / polyMeroHom z₀ F ↔ A * F = E * B := by
  rw [div_eq_div_iff (polyMeroHom_ne_zero z₀ hB) (polyMeroHom_ne_zero z₀ hF), ← map_mul, ← map_mul]
  exact ⟨poly_toMero_injective z₀, congrArg _⟩
private lemma sum_res_eq_div (z₀ : ℂ) (S : Finset ℂ) (α : ℂ → ℂ) :
    (∑ p ∈ S, toMero z₀ (fun _ => α p) / toMero z₀ (fun z => z - p)) =
      polyMeroHom z₀ (∑ p ∈ S, C (α p) * ∏ q ∈ S.erase p, (X - C q)) /
        polyMeroHom z₀ (∏ p ∈ S, (X - C p)) := by
  classical
  rw [eq_div_iff (polyMeroHom_ne_zero z₀
    (Finset.prod_ne_zero_iff.mpr fun p _ => X_sub_C_ne_zero p)), Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mul_prod_erase S _ hp, map_mul, map_mul, polyMeroHom_C, polyMeroHom_X_sub,
    div_mul_eq_mul_div, ← mul_assoc, mul_comm _ (toMero z₀ fun z => z - p), mul_assoc,
    mul_div_cancel_left₀ _ (polyMeroHom_X_sub z₀ p ▸ polyMeroHom_ne_zero z₀ (X_sub_C_ne_zero p))]
private lemma poly_eq_lead_mul_prod_roots (Q : ℂ[X]) (hQ : Q ≠ 0) :
    Q = C Q.leadingCoeff * ∏ p ∈ Q.roots.toFinset, (X - C p) ^ Q.rootMultiplicity p := by
  have _ := hQ; conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots]
  exact congrArg _ ((Finset.prod_multiset_map_count Q.roots _).trans
    (Finset.prod_congr rfl fun _ _ => by rw [count_roots]))
private lemma pf_poly (P Q : ℂ[X]) (hQ : Q ≠ 0) : ∃ (P₀ : ℂ[X]) (c : ℂ → ℕ → ℂ),
    (∀ {F : Type} [Field F] (f : ℂ[X] →+* F), f Q ≠ 0 → f P / f Q = f P₀ + ∑ p ∈ Q.roots.toFinset,
      ∑ j ∈ Finset.Icc 1 (Q.rootMultiplicity p), f (C (c p j)) / f (X - C p) ^ j) ∧
    ∀ p ∈ Q.roots.toFinset, (IsCoprime P Q → c p (Q.rootMultiplicity p) ≠ 0) ∧
      (Q.rootMultiplicity p = 1 → c p 1 = eval p P / eval p (derivative Q)) := by
  classical
  have go (n : ℕ) : ∀ P Q : ℂ[X], Q ≠ 0 → Q.natDegree = n → ∃ (P₀ : ℂ[X]) (c : ℂ → ℕ → ℂ),
      (∀ {F : Type} [Field F] (f : ℂ[X] →+* F), f Q ≠ 0 → f P / f Q = f P₀ +
        ∑ p ∈ Q.roots.toFinset, ∑ j ∈ Finset.Icc 1 (Q.rootMultiplicity p),
          f (C (c p j)) / f (X - C p) ^ j) ∧
      ∀ p ∈ Q.roots.toFinset, ∀ T, Q = (X - C p) ^ Q.rootMultiplicity p * T →
        c p (Q.rootMultiplicity p) * eval p T = eval p P := by
    induction n with
    | zero =>
      intro P Q hQ hd; have hC := eq_C_of_natDegree_eq_zero hd
      refine ⟨C (Q.coeff 0)⁻¹ * P, 0, fun f hf => ?_, fun _ hp => by rw [hC] at hp; simp at hp⟩
      rw [div_eq_iff hf, show Q.roots.toFinset = ∅ by rw [hC]; simp, Finset.sum_empty, add_zero,
        map_mul, mul_right_comm, show f (C (Q.coeff 0)⁻¹) * f Q = 1 by
          conv_lhs => arg 2; rw [hC]
          rw [← map_mul, ← C_mul, inv_mul_cancel₀ fun h => hQ (by rw [hC, h, C_0]), C_1, map_one],
        one_mul]
    | succ n ih =>
      intro P Q hQ hd
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root Q (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
      set k := Q.rootMultiplicity a; have hk := (rootMultiplicity_pos hQ).mpr ha
      obtain ⟨R, hQf, hRa⟩ := rm_dvd hQ a; let α := eval a P / eval a R
      obtain ⟨P₁, hP₁⟩ := dvd_iff_isRoot.mpr (by simp [IsRoot, α, div_mul_cancel₀ _ hRa] :
        IsRoot (P - C α * R) a)
      let Q₁ := (X - C a) ^ (k - 1) * R
      have hQQ : Q = (X - C a) * Q₁ := by
        conv_lhs => rw [hQf]
        rw [show Q.rootMultiplicity a = k - 1 + 1 by omega, pow_succ']; simp [Q₁, mul_assoc]
      have hQ₁ : Q₁ ≠ 0 := fun h => hQ (by rw [hQQ, h, mul_zero])
      obtain ⟨P₀, c, hf, hc⟩ := ih P₁ Q₁ hQ₁ (by
        rw [hQQ, natDegree_mul (X_sub_C_ne_zero a) hQ₁, natDegree_X_sub_C] at hd; omega)
      have hrm (p) : Q.rootMultiplicity p = Q₁.rootMultiplicity p + if p = a then 1 else 0 := by
        rw [hQQ, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero a) hQ₁), add_comm]
        split_ifs with h <;> simp [h, rootMultiplicity_X_sub_C, rootMultiplicity_eq_zero,
          sub_eq_zero]
      have haS := (mem_rfs hQ).mpr ha
      have hka : Q₁.rootMultiplicity a + 1 = k := by simpa using (hrm a).symm
      refine ⟨P₀, fun p j => if p = a ∧ j = k then α else c p j, fun f hfQ => ?_,
        fun p hp T hT => ?_⟩
      · have hfx : f (X - C a) ≠ 0 := fun h => hfQ (by rw [hQQ, map_mul, h, zero_mul])
        rw [eq_add_of_sub_eq hP₁, show f ((X - C a) * P₁ + C α * R) / f Q =
            f P₁ / f Q₁ + f (C α) / f (X - C a) ^ k by
            rw [map_add, add_div, map_mul, map_mul, show f Q = f (X - C a) * f Q₁ by
                rw [hQQ, map_mul], mul_div_mul_left _ _ hfx,
              show f (X - C a) * f Q₁ = f (X - C a) ^ k * f R by
                rw [← map_mul, ← hQQ, hQf, map_mul, map_pow],
              mul_div_mul_right _ _ fun h => hfQ (by rw [hQf, map_mul, h, mul_zero])],
          hf f fun h => hfQ (by rw [hQQ, map_mul, h, mul_zero]),
          Finset.sum_subset (fun p hp => (mem_rfs hQ).mpr (by rw [hQQ]; simp [(mem_rfs hQ₁).mp hp]))
            fun p _ hp => by simp [rootMultiplicity_eq_zero (mt (mem_rfs hQ₁).mpr hp)],
          ← Finset.add_sum_erase _ _ haS, ← Finset.add_sum_erase Q.roots.toFinset _ haS,
          show Q.rootMultiplicity a = Q₁.rootMultiplicity a + 1 from hka.symm,
          Finset.sum_Icc_succ_top (Nat.le_add_left 1 _)]
        simp only [hka, and_self, ite_true, true_and]
        rw [Finset.sum_congr rfl fun j hj => show f (C (if j = k then α else c a j)) / _ =
              f (C (c a j)) / _ by rw [if_neg (by have := Finset.mem_Icc.mp hj; omega)],
          Finset.sum_congr rfl fun p hp => show (∑ j ∈ Finset.Icc 1 (Q.rootMultiplicity p),
              f (C (if p = a ∧ j = k then α else c p j)) / f (X - C p) ^ j) =
              ∑ j ∈ Finset.Icc 1 (Q₁.rootMultiplicity p), f (C (c p j)) / f (X - C p) ^ j by
            have hpa := Finset.ne_of_mem_erase hp; rw [hrm p, if_neg hpa, add_zero]
            exact Finset.sum_congr rfl fun _ _ => by rw [if_neg (hpa ∘ And.left)]]; ring
      · dsimp only; rcases eq_or_ne p a with rfl | hpa
        · rw [if_pos ⟨rfl, rfl⟩, ← mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero p))
            (hQf.symm.trans hT), div_mul_cancel₀ _ hRa]
        · have hpa' := sub_ne_zero.mpr hpa; have hQp := (mem_rfs hQ).mp hp
          have hm : Q.rootMultiplicity p = Q₁.rootMultiplicity p := by simp [hrm p, hpa]
          obtain ⟨S, hS⟩ := pow_rootMultiplicity_dvd Q₁ p
          have eT : T = (X - C a) * S := mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero p))
            (hT.symm.trans (by rw [hm, hQQ]; (conv_lhs => rw [hS]); ring))
          rw [if_neg (hpa ∘ And.left), eT, eval_mul, mul_left_comm, hm, hc p ((mem_rfs hQ₁).mpr
            ((mul_eq_zero.mp (by simpa [hQQ] using hQp)).resolve_left hpa')) S hS]
          have hRp := (mul_eq_zero.mp (by simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
            using (congrArg (eval p) hQf).symm.trans hQp)).resolve_left (pow_ne_zero k hpa')
          simpa [hRp] using congrArg (eval p) (eq_add_of_sub_eq hP₁).symm
  obtain ⟨P₀, c, hf, hc⟩ := go Q.natDegree P Q hQ rfl; refine ⟨P₀, c, hf, fun p hp => ?_⟩
  obtain ⟨R, hQf, hRp⟩ := rm_dvd hQ p; have he := hc p hp R hQf
  exact ⟨fun h h0 => coprime_eval_ne h ((mem_rfs hQ).mp hp) (by simp [← he, h0]), fun hm => by
    rw [hm] at hQf he; rw [show eval p (derivative Q) = eval p R by
      simpa [derivative_mul] using congrArg (eval p ∘ derivative) hQf, eq_div_iff hRp, he]⟩
private lemma partial_fractions_complex (P Q : ℂ[X]) (hQ : Q ≠ 0) :
    ∃ (P₀ : ℂ[X]) (c : ℂ → ℕ → ℂ),
      (∀ z : ℂ, eval z Q ≠ 0 → eval z P / eval z Q = eval z P₀ +
        ∑ p ∈ Q.roots.toFinset, ∑ j ∈ Finset.Icc 1 (Q.rootMultiplicity p), c p j / (z - p) ^ j) ∧
      (∀ z₀ : ℂ, toMero z₀ (fun z => eval z P) / toMero z₀ (fun z => eval z Q) =
        toMero z₀ (fun z => eval z P₀) + ∑ p ∈ Q.roots.toFinset,
          ∑ j ∈ Finset.Icc 1 (Q.rootMultiplicity p),
            toMero z₀ (fun _ => c p j) / toMero z₀ (fun z => z - p) ^ j) ∧
      (∀ p ∈ Q.roots.toFinset, (IsCoprime P Q → c p (Q.rootMultiplicity p) ≠ 0) ∧
        (Q.rootMultiplicity p = 1 → c p 1 = eval p P / eval p (derivative Q))) :=
  let ⟨P₀, c, hf, hr⟩ := pf_poly P Q hQ
  ⟨P₀, c, fun z hz => by simpa using hf (evalRingHom z) hz, fun z₀ => by
    have h := hf (polyMeroHom z₀) (polyMeroHom_ne_zero z₀ hQ)
    simp only [polyMeroHom_C, polyMeroHom_X_sub] at h; exact h, hr⟩
private lemma rat_no_deriv_of_nonzero_res (z₀ : ℂ) (S : Finset ℂ) (α : ℂ → ℂ) {p₀ : ℂ}
    (hp₀ : p₀ ∈ S) (hα : α p₀ ≠ 0) :
    ¬ ∃ r ∈ ratSubfield z₀, meroDeriv z₀ r =
      ∑ p ∈ S, toMero z₀ (fun _ => α p) / toMero z₀ (fun z => z - p) := by
  classical
  rintro ⟨r, hr, hreq⟩; obtain ⟨A, B, hB, _, rfl⟩ := rat_coprime_repr z₀ hr
  let Pr : ℂ[X] := ∏ p ∈ S, (X - C p)
  have hpol := (poly_div_eq_iff z₀ (pow_ne_zero 2 hB) (Finset.prod_ne_zero_iff.mpr fun p _ =>
    X_sub_C_ne_zero p)).mp ((rat_deriv_poly_div z₀ A B).symm.trans (hreq.trans
      (sum_res_eq_div z₀ S α)))
  let U := S ∪ B.roots.toFinset; let T := U.erase p₀
  obtain ⟨R, hR, hsep⟩ : ∃ R : ℝ, 0 < R ∧ ∀ q ∈ T, R < ‖q - p₀‖ :=
    if h : T.Nonempty then let ⟨_, hq, hm⟩ := T.exists_min_image (‖· - p₀‖) h
      have p := norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq))
      ⟨_, half_pos p, fun _ r => (half_lt_self p).trans_le (hm _ r)⟩
    else ⟨1, one_pos, fun q r => (h ⟨q, r⟩).elim⟩
  have hnR : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hR]
  have hnU {q} (hq : q ∈ U) : ‖q - p₀‖ ≠ R := fun e => (eq_or_ne q p₀).elim
    (fun h => hR.ne (by simpa [h] using e)) fun h =>
      (hsep q (Finset.mem_erase.mpr ⟨h, hq⟩)).ne e.symm
  have hnT {u q : ℂ} (hu : ‖u‖ = 1) (hq : q ∈ U) : p₀ + R * u - q ≠ 0 := sub_ne_zero.mpr fun e =>
    hnU hq (by rw [← e, add_sub_cancel_left, norm_mul, hu, mul_one, hnR])
  have hBz {u} (hu : ‖u‖ = 1) : eval (p₀ + R * u) B ≠ 0 :=
    mt (Finset.mem_union_right _ ∘ (mem_rfs hB).mpr) fun h => hnT hu h (sub_self _)
  have h0 := (cRes_congr (z₀ := p₀) (α := R) (g₁ := fun z => ∑ p ∈ S, α p * (z - p)⁻¹)
    (g₂ := fun z => eval z (derivative A * B - A * derivative B) / eval z B ^ 2) fun u hu => by
      have hP : eval (p₀ + R * u) Pr ≠ 0 := by
        rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun _ h =>
          by simpa using hnT hu (Finset.mem_union_left _ h)
      refine (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 (hBz hu)) hP) ?_).symm
      rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 (hBz hu)), ← eval_mul, hpol]
      simp only [eval_mul, eval_pow, eval_finsetSum, eval_C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p h => ?_
      have := hnT hu (Finset.mem_union_left _ h)
      rw [show eval (p₀ + R * u) Pr = (p₀ + R * u - p) * eval (p₀ + R * u)
        (∏ q ∈ S.erase p, (X - C q)) by dsimp [Pr]; rw [← Finset.mul_prod_erase S _ h]; simp]
      field_simp).trans (cRes_deriv_zero (fun z => eval z A / eval z B) _ fun _ h =>
      by simpa using (A.hasDerivAt _).fun_div (B.hasDerivAt _) (hBz h))
  rw [cRes_sum_inv (ofReal_ne_zero.mpr hR.ne') S α fun _ h => by
      rw [hnR]; exact hnU (Finset.mem_union_left _ h), Finset.sum_eq_single p₀
      (fun _ hp h => if_neg (by rw [hnR]; exact (hsep _ (Finset.mem_erase.mpr
        ⟨h, Finset.mem_union_left _ hp⟩)).not_gt)) (by simp [hp₀]),
    if_pos (by rw [hnR, sub_self, norm_zero]; exact hR)] at h0
  exact hα h0
private lemma rat_integral_decomp (P Q : ℂ[X]) (hQ0 : eval (0 : ℂ) Q ≠ 0) :
    ∃ (A B : ℂ[X]) (c : ℂ → ℂ), eval (0 : ℂ) B ≠ 0 ∧ B.roots.toFinset ⊆ Q.roots.toFinset ∧
      eval (0 : ℂ) A = 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt
        (fun x => eval x A / eval x B + ∑ p ∈ Q.roots.toFinset, c p * log (1 - x / p))
        (eval z P / eval z Q) z) ∧
      ((∃ r ∈ ratSubfield 0, meroDeriv 0 r =
          toMero 0 (fun z => eval z P) / toMero 0 (fun z => eval z Q)) ↔
        ∀ p ∈ Q.roots.toFinset, c p = 0) := by
  classical
  have hQ : Q ≠ 0 := fun h => hQ0 (by simp [h]); let S := Q.roots.toFinset
  obtain ⟨P₀, cf, hpt, _, _⟩ := partial_fractions_complex P Q hQ; let m := Q.rootMultiplicity
  have hp0 {p} (hp : p ∈ S) : p ≠ 0 := fun e => hQ0 (e ▸ (mem_rfs hQ).mp hp)
  let B : ℂ[X] := ∏ p ∈ S, (X - C p) ^ (m p - 1)
  have hB0 : eval (0 : ℂ) B ≠ 0 := by
    rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun _ h =>
      by simpa using pow_ne_zero _ (neg_ne_zero.mpr (hp0 h))
  let d (p : ℂ) (j : ℕ) : ℂ := -cf p j / (j - 1 : ℕ)
  let g (p : ℂ) (j : ℕ) (x : ℂ) := d p j * ((x - p) ^ (j - 1))⁻¹ - d p j / (-p) ^ (j - 1)
  let A := intPoly P₀ * B + ∑ p ∈ S, (∑ j ∈ Finset.Icc 2 (m p), (C (d p j) * (X - C p) ^ (m p - j) -
    C (d p j / (-p) ^ (j - 1)) * (X - C p) ^ (m p - 1))) * ∏ q ∈ S.erase p, (X - C q) ^ (m q - 1)
  have hAB {x} (hx : eval x B ≠ 0) :
      eval x A / eval x B = eval x (intPoly P₀) + ∑ p ∈ S, ∑ j ∈ Finset.Icc 2 (m p), g p j x := by
    rw [div_eq_iff hx, add_mul]; simp only [A, g, eval_add, eval_mul, eval_finsetSum, eval_sub,
      eval_C, eval_pow, eval_X, Finset.sum_mul]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun p hp => ?_)
    have hBf : eval x B = (x - p) ^ (m p - 1) * eval x (∏ q ∈ S.erase p, (X - C q) ^ (m q - 1)) :=
      by dsimp [B]; rw [← Finset.mul_prod_erase S _ hp]; simp
    rw [hBf]; refine Finset.sum_congr rfl fun j hj => ?_; have := Finset.mem_Icc.mp hj
    have hxp : (x - p) ^ (j - 1) ≠ 0 :=
      pow_ne_zero _ fun e => hx (by simp [hBf, e, zero_pow (by omega : m p - 1 ≠ 0)])
    rw [show (x - p) ^ (m p - 1) = (x - p) ^ (m p - j) * (x - p) ^ (j - 1) by
      rw [← pow_add, show m p - j + (j - 1) = m p - 1 by omega]]; field_simp [hxp]
  have hBr : B.roots.toFinset ⊆ S := fun p hp => by
    obtain ⟨q, hq, h0⟩ := Finset.prod_eq_zero_iff.mp
      (eval_prod S _ p ▸ (mem_rfs fun h => hB0 (by simp [h])).mp hp)
    rwa [sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show (p - q) ^ _ = 0 by simpa using h0))]
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun x => eval x A / eval x B +
      ∑ p ∈ S, cf p 1 * log (1 - x / p)) (eval z P / eval z Q) z := by
    filter_upwards [poly_ev_ne hQ0, poly_ev_ne hB0, (eventually_all_finset S).mpr fun p hp =>
      Metric.ball_mem_nhds (0 : ℂ) (norm_pos_iff.mpr (hp0 hp))] with z hzQ hzB hzb
    refine (((((intPoly P₀).hasDerivAt z).add (HasDerivAt.fun_sum fun p hp =>
      HasDerivAt.fun_sum fun j hj => show HasDerivAt (g p j) (cf p j / (z - p) ^ j) z from ?_)
      ).congr_of_eventuallyEq ((poly_ev_ne hzB).mono fun _ => hAB)).add
      (HasDerivAt.fun_sum fun p hp => (hasDerivAt_log_one_sub_zero
        (by simpa using hzb p hp)).1.const_mul (cf p 1))).congr_deriv ?_
    · have := Finset.mem_Icc.mp hj; have hj0 : ((j - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega)
      have hzp : z - p ≠ 0 := fun e => lt_irrefl ‖p‖ (by simpa [sub_eq_zero.mp e] using hzb p hp)
      exact ((((((hasDerivAt_id z).sub_const p).pow (j - 1)).inv (pow_ne_zero _ hzp)).const_mul
        (d p j)).sub_const _).congr_deriv (by
          simp only [d, id_eq, Pi.pow_apply, mul_one, show j - 1 - 1 = j - 2 by omega]
          rw [← pow_mul, show (j - 1) * 2 = j - 2 + j by omega, pow_add]
          field_simp [hj0, pow_ne_zero (j - 2) hzp, pow_ne_zero j hzp])
    · rw [derivative_intPoly, hpt z hzQ, add_assoc, ← Finset.sum_add_distrib]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun p hp => ?_)
      have : 1 ≤ m p := (rootMultiplicity_pos hQ).mpr ((mem_rfs hQ).mp hp)
      rw [show Finset.Icc 1 (m p) = insert 1 (Finset.Icc 2 (m p)) by ext; simp; omega,
        Finset.sum_insert (by simp), pow_one, div_eq_mul_inv, add_comm]
  have ha := (poly_analyticAt A 0).fun_div (poly_analyticAt B 0) hB0
  obtain ⟨hLa, hLd⟩ := deriv_log_sum_zero (fun h => hp0 h rfl) (cf · 1)
  have hrM : polyMeroHom 0 P / polyMeroHom 0 Q - meroDeriv 0 (polyMeroHom 0 A / polyMeroHom 0 B) =
      ∑ p ∈ S, toMero 0 (fun _ => cf p 1) / toMero 0 (· - p) := (eq_sub_of_add_eq' <| by
    have h := meroDeriv_toMero_of_hasDerivAt (ha.fun_add hLa) hd
    rwa [toMero_rat P Q hQ0, toMero_add ha hLa, toMero_rat A B hB0, (meroDeriv_isFieldDeriv 0).1,
      hLd] at h).symm
  exact ⟨A, B, (cf · 1), hB0, hBr, (div_eq_zero_iff.mp (by
      simpa [g, intPoly_eval_zero, div_eq_mul_inv] using hAB hB0)).resolve_right hB0, hd,
    ⟨fun ⟨r, a, b⟩ _ h => by_contra fun c => rat_no_deriv_of_nonzero_res 0 S _ h c
      ⟨_, (ratSubfield 0).sub_mem a (rat_div_mem 0 A B),
        by rw [(meroDeriv_isFieldDeriv 0).map_sub, ← hrM]; exact congrArg (· - _) b⟩,
     fun h => ⟨_, rat_div_mem 0 A B, (sub_eq_zero.mp (hrM.trans <| Finset.sum_eq_zero fun p m =>
      by simp [h p m, toMero_zero])).symm⟩⟩⟩
private lemma le_adj {Ω : Type*} [Field Ω] {K : Subfield Ω} {θ : Ω} : K ≤ adjSub K θ :=
  fun _ h => Subfield.subset_closure (Or.inl h)
private lemma mem_adj {Ω : Type*} [Field Ω] {K : Subfield Ω} {θ : Ω} : θ ∈ adjSub K θ :=
  Subfield.subset_closure (Or.inr rfl)
private lemma adjLog_isDiff {Ω : Type*} [Field Ω] {D : Ω → Ω} (hD : IsFieldDeriv D)
    {K : Subfield Ω} (hK : IsDiffSubfield D K) {θ d : Ω} (hd : d ∈ K) (hθ : D θ = d) :
    IsDiffSubfield D (adjSub K θ) := isDiffSubfield_closure hD <| by
  rintro _ (h | rfl); exacts [le_adj (hK _ h), hθ ▸ le_adj hd]
private lemma adjLog_equiv {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} (hD : IsFieldDeriv D)
    {K : Subfield Ω} (hcK : ∀ x, D x = 0 → x ∈ K) (hK : IsDiffSubfield D K) {θ d : Ω} (hd : d ∈ K)
    (hθ : D θ = d) (hno : ¬ ∃ y ∈ K, D y = d) : ∃ e : FractionRing K[X] ≃+* adjSub K θ,
      (∀ P : K[X], (e (algebraMap K[X] _ P)).1 = eval₂ K.subtype θ P) ∧
      (∀ r, D (e r).1 = (e (ratFuncDeriv _ (hD.restrict hK) (C ⟨d, hd⟩) r)).1) ∧
      ∀ r, ratFuncDeriv _ (hD.restrict hK) (C ⟨d, hd⟩) r = 0 →
        ∃ a : K, r = algebraMap K[X] _ (C a) :=
  let ⟨e, hP, hR⟩ := ratFunc_equiv_of_trans hD hK (log_transcendental_of_no_deriv hD hK hd hθ hno)
    (C ⟨d, hd⟩) (by simpa using hθ)
  ⟨e, hP, hR, adjSub_hconst_gen hD hcK hK _ e hP hR⟩
private lemma polyDeriv_log_coeff {F : Type*} [Field F] {D : F → F} (hD : IsFieldDeriv D) (d : F)
    (Q : F[X]) (k : ℕ) : (polyDeriv D hD (C d) Q).coeff k =
      D (Q.coeff k) + (k + 1 : ℕ) * Q.coeff (k + 1) * d := by
  simp only [polyDeriv, coeff_add, coeff_mapCoeffs hD, coeff_mul_C, coeff_derivative]
  push_cast; ring
private lemma polyDeriv_log_deg_le {F : Type*} [Field F] [CharZero F] {D : F → F}
    (hD : IsFieldDeriv D) {d : F} (hno : ¬ ∃ y, D y = d) {Q : F[X]} (n : ℕ)
    (hh : ∀ k ≥ n, (polyDeriv D hD (C d) Q).coeff k = 0) : Q.natDegree ≤ n := by_contra fun hg => by
  set k := Q.natDegree; have h1 := hh (k - 1) (by omega)
  have hck : D (Q.coeff k) = 0 := by
    simpa [polyDeriv_log_coeff, coeff_eq_zero_of_natDegree_lt k.lt_succ_self] using hh k (by omega)
  have hk0 : (k : F) * Q.coeff k ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : k ≠ 0))
    (leadingCoeff_ne_zero.mpr fun h => by simp [k, h] at hg)
  rw [polyDeriv_log_coeff, show k - 1 + 1 = k by omega] at h1
  refine hno ⟨-(Q.coeff (k - 1) / (k * Q.coeff k)), ?_⟩
  simp only [hD.map_neg, hD.map_div, hD.2, hD.map_natCast, hck, mul_zero, zero_mul, add_zero,
    sub_zero, sq, mul_div_mul_right _ _ hk0, ← neg_div, div_eq_iff hk0]; linear_combination -h1
private lemma adjLog_deg1 {w : ℂ} {K : Subfield (MeroGerm w)} (h0 : ratSubfield w ≤ K)
    (hK : IsDiffSubfield (meroDeriv w) K) {θ d : MeroGerm w} (hd : d ∈ K) (hθ : meroDeriv w θ = d)
    (hno : ¬ ∃ y ∈ K, meroDeriv w y = d) {a b : MeroGerm w} (ha : a ∈ K) (hb : b ∈ K)
    {g : adjSub K θ} (hg : g.1 = a * θ + b) (hL : HasLiouvilleForm (fun x : adjSub K θ =>
      ⟨meroDeriv w x.1, adjLog_isDiff (meroDeriv_isFieldDeriv w) hK hd hθ _ x.2⟩) g) :
    ∃ (γ : ℂ) (q : MeroGerm w) (hq : q ∈ K), a = meroDeriv w q + cM w (2 * γ) * d ∧
      HasLiouvilleForm (fun x : K => ⟨meroDeriv w x.1, hK _ x.2⟩)
        ⟨b - q * d, K.sub_mem hb (K.mul_mem hq hd)⟩ := by
  have hDK := (meroDeriv_isFieldDeriv w).restrict hK; let G : K[X] := C ⟨a, ha⟩ * X + C ⟨b, hb⟩
  obtain ⟨e, heP, heD, hcst⟩ := adjLog_equiv (meroDeriv_isFieldDeriv w)
    (fun _ => (h0 <| ratSubfield_const w _ ·)) hK hd hθ hno
  obtain ⟨Q, m, c, u, hc, hu, hGQ⟩ := log_trans_poly_liouville hDK ⟨d, hd⟩ hcst
    (hasLiouvilleForm_of_equiv e (fun x => Subtype.ext (heD x))
      (by rwa [show e (algebraMap K[X] _ G) = g from Subtype.ext (by simp [G, heP, hg])]))
  have := polyDeriv_log_deg_le hDK (d := ⟨d, hd⟩) (fun ⟨y, h⟩ => hno ⟨y.1, y.2,
    congrArg Subtype.val h⟩) 2 fun k hk => by
      simpa [G, coeff_X, coeff_C_of_ne_zero (by omega : k ≠ 0), show 1 ≠ k by omega]
        using (congrArg (·.coeff k) hGQ).symm
  have h2 := congrArg (·.coeff 2) hGQ; have h1 := congrArg (·.coeff 1) hGQ
  have h0' := congrArg (fun R => (R.coeff 0).1) hGQ
  simp only [G, coeff_add, coeff_C_mul, coeff_X, polyDeriv_log_coeff, coeff_C,
    coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < 3)] at h2 h1 h0'; norm_num at h2 h1 h0'
  obtain ⟨γ, hγ⟩ := (meroDeriv_eq_zero_iff w _).mp (congrArg Subtype.val h2.symm)
  exact ⟨γ, _, (Q.coeff 1).2, (congrArg Subtype.val h1).trans
      (by push_cast; rw [hγ, ← cM_apply]; simp only [map_mul, map_ofNat, map_one]; rfl),
    ⟨Q.coeff 0, m, c, u, hc, hu, Subtype.ext (by push_cast at h0' ⊢; linear_combination h0')⟩⟩
private noncomputable def logSubfield (w : ℂ) (S : Finset ℂ) (l : ℂ → ℂ → ℂ) :
    Subfield (MeroGerm w) := Subfield.closure (ratSubfield w ∪ (fun p => toMero w (l p)) '' S)
private lemma iter_log_no_deriv (w : ℂ) (S : Finset ℂ) (hw : w ∉ S) (l : ℂ → ℂ → ℂ)
    (hl : ∀ p ∈ S, AnalyticAt ℂ (l p) w ∧ ∀ᶠ z in 𝓝 w, HasDerivAt (l p) (z - p)⁻¹ z) :
    IsDiffSubfield (meroDeriv w) (logSubfield w S l) ∧ ∀ (T : Finset ℂ) (α : ℂ → ℂ), Disjoint S T →
      (∃ y ∈ logSubfield w S l, meroDeriv w y = ∑ q ∈ T, toMero w (fun _ => α q) / toMero w (· - q))
      → ∀ q ∈ T, α q = 0 := by
  classical
  have hD := meroDeriv_isFieldDeriv w
  induction S using Finset.induction_on with
  | empty =>
    rw [show logSubfield w ∅ l = ratSubfield w by simp [logSubfield, Subfield.closure_eq]]
    exact ⟨ratSubfield_isDiffSubfield w, fun T α _ hy _ hq =>
      by_contra fun hn => rat_no_deriv_of_nonzero_res w T α hq hn hy⟩
  | @insert p S hp ih =>
    obtain ⟨hKS, hnoS⟩ := ih (hw ∘ Finset.mem_insert_of_mem) fun _ h =>
      hl _ (Finset.mem_insert_of_mem h)
    let K := logSubfield w S l; have hle : ratSubfield w ≤ K := fun _ h =>
      Subfield.subset_closure (Or.inl h)
    have hpi := Finset.mem_insert_self p S; have hd := hle (res_mem_rat w 1 p)
    have hθ := meroDeriv_log_at (fun e : w = p => hw (e ▸ hpi)) (hl p hpi).1 (hl p hpi).2
    rw [show logSubfield w (insert p S) l = adjSub K (toMero w (l p)) by
      simp only [logSubfield, K, adjSub, Finset.coe_insert, image_insert_eq]
      refine le_antisymm (Subfield.closure_le.mpr ?_) (Subfield.closure_le.mpr ?_)
      · rintro _ (h | rfl | h)
        exacts [le_adj (hle h), mem_adj, le_adj (Subfield.subset_closure (Or.inr h))]
      · rintro _ (h | rfl); exacts [Subfield.closure_mono (union_subset_union_right _
          (subset_insert _ _)) h, Subfield.subset_closure (Or.inr (Or.inl rfl))]]
    refine ⟨adjLog_isDiff hD hKS hd hθ, fun T α hdj ⟨y, hy, hye⟩ q hq => ?_⟩
    have hpT := Finset.disjoint_left.mp hdj hpi
    have hno : ¬ ∃ u ∈ K, meroDeriv w u = _ := fun h =>
      one_ne_zero (hnoS {p} 1 (by simp [hp]) (by simpa using h) p (by simp))
    have hDK := hD.restrict hKS; let dK : K := ⟨_, hd⟩
    let g : K := ⟨∑ r ∈ T, _, K.sum_mem fun r _ => hle (res_mem_rat w (α r) r)⟩
    obtain ⟨e, heP, heD, hcst⟩ := adjLog_equiv hD (fun _ => (hle <| ratSubfield_const w _ ·)) hKS
      hd hθ hno
    have hrD : ratFuncDeriv _ hDK (C dK) (e.symm ⟨y, hy⟩) = algebraMap K[X] _ (C g) :=
      e.injective (Subtype.ext (by rw [← heD, e.apply_symm_apply, heP, eval₂_C]; exact hye))
    obtain ⟨Q, hrQ⟩ := poly_of_forall_isLocalAt fun P hPm hPi => isLocalAt_of_linear_ode hDK hPi
      (log_step_not_dvd_polyDeriv hDK dK hcst hPm hPi) (by simpa using isLocalAt_poly hPi 0)
      (isLocalAt_poly hPi _) (by rw [zero_mul, add_zero, hrD])
    have hQ : polyDeriv _ hDK (C dK) Q = C g :=
      IsFractionRing.injective K[X] (FractionRing K[X]) (by rwa [hrQ, ratFuncDeriv_of_poly] at hrD)
    have hdeg := polyDeriv_log_deg_le hDK (d := dK) (fun ⟨u, h⟩ => hno ⟨u.1, u.2,
      congrArg Subtype.val h⟩) 1 fun _ hk => by rw [hQ, coeff_C_of_ne_zero (by omega)]
    obtain ⟨c, hc⟩ := (meroDeriv_eq_zero_iff w _).mp (congrArg Subtype.val <| by
      simpa [polyDeriv_log_coeff, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < 2)]
        using congrArg (·.coeff 1) hQ)
    have hc0 := congrArg (fun R => (R.coeff 0).1) hQ
    simp only [g, dK, polyDeriv_log_coeff, coeff_C_zero, zero_add, Nat.cast_one, one_mul,
      Subfield.coe_add, Subfield.coe_mul, hc, toMero_one, mul_one_div] at hc0
    simpa [show q ≠ p from fun e => hpT (e ▸ hq)] using hnoS (insert p T)
      (fun r => if r = p then -c else α r) (by simp [hp, hdj.mono_left (Finset.subset_insert p S)])
      ⟨_, (Q.coeff 0).2, by
        rw [Finset.sum_insert hpT, if_pos rfl, toMero_neg analyticAt_const, neg_div,
          Finset.sum_congr rfl fun r hr => by rw [if_neg fun e : r = p => hpT (e ▸ hr)]]
        linear_combination hc0⟩ q (Finset.mem_insert_of_mem hq)
private lemma analytic_continue_log_rel {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (h0U : (0 : ℂ) ∈ U) (S : Finset ℂ) (h0S : (0 : ℂ) ∉ S) (Φ : ℂ → (ℂ → ℂ) → ℂ)
    (hcg : ∀ z u v, (∀ p ∈ S, u p = v p) → Φ z u = Φ z v)
    (han : ∀ {V} (l : ℂ → ℂ → ℂ), V ⊆ U \ S → (∀ p ∈ S, AnalyticOnNhd ℂ (l p) V) →
      AnalyticOnNhd ℂ (fun z => Φ z (l · z)) V)
    (h0 : ∀ᶠ z in 𝓝 0, Φ z (fun p => log (1 - z / p)) = 0) {x : ℂ} (hx : x ∈ U) (hxS : x ∉ S) :
    ∃ l : ℂ → ℂ → ℂ, (∀ p ∈ S, AnalyticAt ℂ (l p) x ∧ ∀ᶠ z in 𝓝 x, HasDerivAt (l p) (z - p)⁻¹ z) ∧
      ∀ᶠ z in 𝓝 x, Φ z (l · z) = 0 := by
  let U' := U \ (S : Set ℂ); have hU' := hUo.sdiff S.finite_toSet.isClosed
  let P (l : ℂ → ℂ → ℂ) (p z : ℂ) := AnalyticAt ℂ (l p) z ∧ HasDerivAt (l p) (z - p)⁻¹ z
  let W := {w ∈ U' | ∃ l, (∀ p ∈ S, ∀ᶠ z in 𝓝 w, P l p z) ∧ ∀ᶠ z in 𝓝 w, Φ z (l · z) = 0}
  have hWo : IsOpen W := isOpen_iff_mem_nhds.mpr fun w ⟨hw, l, hl, hs⟩ =>
    let ⟨V, hV, hVo, hwV⟩ := eventually_nhds_iff.mp
      (inter_mem (hU'.mem_nhds hw) (inter_mem ((eventually_all_finset S).mpr hl) hs))
    mem_of_superset (hVo.mem_nhds hwV) fun y hy => ⟨(hV y hy).1, l,
      fun p hp => mem_of_superset (hVo.mem_nhds hy) fun u hu => (hV u hu).2.1 p hp,
      mem_of_superset (hVo.mem_nhds hy) fun u hu => (hV u hu).2.2⟩
  have hWn : IsOpen (U' \ W) := Metric.isOpen_iff.mpr fun w ⟨hw, hnW⟩ => by
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (inter_mem (hU'.mem_nhds hw)
      ((eventually_all_finset S).mpr fun p hp => Metric.ball_mem_nhds w
        (norm_pos_iff.mpr (sub_ne_zero.mpr fun e : p = w => hw.2 (e ▸ hp)))))
    refine ⟨r, hr, fun y hy => ⟨(hb hy).1, fun ⟨_, l', hl', hs'⟩ => hnW ?_⟩⟩
    let l (p z : ℂ) := log (1 - (z - w) / (p - w)) + (l' p y - log (1 - (y - w) / (p - w)))
    have hl {p z} (hp : p ∈ S) (hz : z ∈ Metric.ball w r) : P l p z :=
      let ⟨_, d, a⟩ := hasDerivAt_log_one_sub_ball ((hb hz).2 p hp)
      ⟨a.add analyticAt_const, d.add_const _⟩
    have hbr := Metric.ball_mem_nhds w hr
    exact ⟨hw, l, fun p hp => mem_of_superset hbr fun _ => hl hp, mem_of_superset hbr <|
      (han l (fun _ h => (hb h).1) fun _ hp _ h => (hl hp h).1
        ).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball w r).isPreconnected hy <| by
        filter_upwards [(eventually_all_finset S).mpr fun p hp => eventuallyEq_of_hasDerivAt_eq
          (by simp [l]) ((hl' p hp).mono fun _ => And.right)
          (mem_of_superset (Metric.isOpen_ball.mem_nhds hy) fun _ h => (hl hp h).2), hs']
          with z h1 h2; exact (hcg z _ _ fun p hp => (h1 p hp).symm).trans h2⟩
  obtain ⟨_, l, hl, hs⟩ : x ∈ W := by_contra fun hn =>
    let ⟨_, _, h1, _, h2⟩ := isPreconnected_sdiff_finset hUo hUc S W (U' \ W) hWo hWn
      (fun u hu => (em (u ∈ W)).imp_right (⟨hu, ·⟩)) ⟨0, ⟨h0U, h0S⟩, ⟨h0U, h0S⟩, _,
        fun p hp => mem_of_superset (Metric.ball_mem_nhds 0 (norm_pos_iff.mpr fun e =>
          h0S (e ▸ hp))) fun _ h => (hasDerivAt_log_one_sub_zero (by simpa using h)).symm, h0⟩
      ⟨x, ⟨hx, hxS⟩, ⟨hx, hxS⟩, hn⟩; h2 h1
  exact ⟨l, fun p hp => ⟨(hl p hp).self_of_nhds.1, (hl p hp).mono fun _ => And.right⟩, hs⟩

/-- Every Picard iterate of `y' = P(t)/Q(t) + b(t)y` (`Q(0) ≠ 0`, `b ∈ ℂ[t]`) is elementary. -/
theorem linear_rational_poly_hom_elementary (P Q b : ℂ[X]) (hQ0 : eval (0 : ℂ) Q ≠ 0)
    {φ : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq (fun p => eval p.1 P / eval p.1 Q + eval p.1 b * p.2) φ) :
    ∀ k : ℕ, IsElementaryAt (φ k) 0 := by
  classical
  have hQ : Q ≠ 0 := fun h => hQ0 (by simp [h]); let S := Q.roots.toFinset
  suffices ∀ k, ∃ (A B : ℂ[X]) (F : ℂ → ℂ[X]), eval (0 : ℂ) B ≠ 0 ∧ B.roots.toFinset ⊆ S ∧
      φ k =ᶠ[𝓝 0] fun x => eval x A / eval x B + ∑ p ∈ S, eval x (F p) * log (1 - x / p) from
    fun k => let ⟨A, B, F, hB, _, he⟩ := this k
      (((IsElementaryAt.poly A 0).div (IsElementaryAt.poly B 0) hB).add (IsElementaryAt.finset_sum
        S _ 0 fun p _ => (IsElementaryAt.poly (F p) 0).mul IsElementaryAt.log_one_sub_div)).congr
        he.symm
  refine Nat.rec ⟨0, 1, 0, by simp, by simp, hφ.1.trans (by simp)⟩
    fun k ⟨A, B, F, hB0, hBs, hk⟩ => ?_
  have hB : B ≠ 0 := fun h => hB0 (by simp [h]); let T := (Q * B).roots.toFinset
  have hTs : T ⊆ S := fun x hx => (by rwa [mem_rfs (mul_ne_zero hQ hB), eval_mul, mul_eq_zero]
    at hx : _ ∨ _).elim (mem_rfs hQ).mpr fun h => hBs ((mem_rfs hB).mpr h)
  obtain ⟨A', B', c, hB'0, hB's, hA'0, hd', _⟩ :=
    rat_integral_decomp (P * B + b * A * Q) (Q * B) (by simp [hQ0, hB0])
  let Rt (p) := (b * F p).comp (X + C p); let Sp (p) := intPoly (Rt p) /ₘ X
  let R₁ (p) := (intPoly (Rt p)).comp (X - C p)
  let R₀ (p) := C (eval (-p) (intPoly (Sp p))) - (intPoly (Sp p)).comp (X - C p)
  have hdR (p) (hp : p ∈ S) : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt
      (fun x => eval x (R₁ p) * log (1 - x / p) + eval x (R₀ p))
      (eval z (b * F p) * log (1 - z / p)) z :=
    mem_of_superset (Metric.ball_mem_nhds 0
      (norm_pos_iff.mpr fun e : p = 0 => hQ0 (e ▸ (mem_rfs hQ).mp hp))) fun z hz => by
        rw [Metric.mem_ball, dist_zero_right] at hz
        obtain ⟨U, hU⟩ := dvd_iff_isRoot.mpr (intPoly_eval_zero (Rt p))
        have hzp : z - p ≠ 0 := fun e => hz.ne (by rw [sub_eq_zero.mp e])
        refine ((((R₁ p).hasDerivAt z).mul (hasDerivAt_log_one_sub_zero hz).1).add
          ((R₀ p).hasDerivAt z)).congr_deriv ?_
        have hS : Sp p = U := by simp [Sp, hU, mul_divByMonic_cancel_left _ monic_X]
        simp only [R₁, R₀, derivative_sub, derivative_comp, derivative_intPoly, derivative_X,
          derivative_C, sub_zero, one_mul, zero_sub, eval_neg, eval_sub, eval_comp, eval_mul,
          eval_X, eval_C]
        rw [show eval (z - p) (Rt p) = eval z b * eval z (F p) by simp [Rt, eval_comp], hS,
          show eval (z - p) (intPoly (Rt p)) = (z - p) * eval (z - p) U by
            simpa using congrArg (eval (z - p)) hU,
          mul_right_comm (z - p), mul_inv_cancel₀ hzp, one_mul, add_neg_cancel_right]
  refine ⟨A' + B' * ∑ p ∈ S, R₀ p, B', fun p => R₁ p + if p ∈ T then C (c p) else 0, hB'0,
    hB's.trans hTs, eventuallyEq_of_hasDerivAt_eq
      ((hφ.2 k).1.trans (by simp [R₀, hA'0, eval_finsetSum, eval_comp])) (hφ.2 k).2 ?_⟩
  filter_upwards [hk, hd', (eventually_all_finset S).mpr hdR, poly_ev_ne hQ0, poly_ev_ne hB0,
    poly_ev_ne hB'0] with z hφz hdr hrl hzQ hzB hzB'
  refine ((hdr.fun_add (HasDerivAt.fun_sum hrl)).congr_of_eventuallyEq ((poly_ev_ne hzB').mono
    fun x hx => ?_)).congr_deriv (by simp [hφz, mul_add, Finset.mul_sum]; field_simp; ring)
  dsimp only; rw [show (∑ p ∈ T, c p * log (1 - x / p)) = ∑ p ∈ S, (if p ∈ T then c p else 0) *
    log (1 - x / p) from (Finset.sum_congr rfl fun _ h => by simp [h]).trans
      (Finset.sum_subset hTs fun _ _ h => by simp [h])]
  simp only [eval_add, eval_mul, eval_finsetSum, add_div, mul_div_cancel_left₀ _ hx, add_mul,
    Finset.sum_add_distrib, apply_ite (eval x), eval_C, eval_zero, ite_mul, zero_mul]; ring
private noncomputable abbrev ulL (g l : ℂ → ℂ) (x : ℂ) : ((ℤ × ℕ) →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun e => g x ^ e.1 * l x ^ e.2
private lemma zpow_isElem {f : ℂ → ℂ} (P : ℂ[X]) (hf : ∀ x, eval x P = f x) (h0 : f 0 ≠ 0) :
    ∀ n : ℤ, IsElementaryAt (fun x => f x ^ n) 0
  | .ofNat k => (IsElementaryAt.poly (P ^ k) 0).congr (Eventually.of_forall fun _ => by simp [hf])
  | .negSucc k => ((IsElementaryAt.const 1 0).div (IsElementaryAt.poly (P ^ (k + 1)) 0)
      (by simp [hf, h0])).congr (Eventually.of_forall fun _ => by simp [hf, zpow_negSucc])
private lemma ulL_prim (g : ℂ → ℂ) (n : ℤ) (j : ℕ) : ∃ v : (ℤ × ℕ) →₀ ℂ,
    (∀ l, l 0 = 0 → ulL g l 0 v = 0) ∧ ∀ (l : ℂ → ℂ) {b z}, g z ≠ 0 → HasDerivAt g (b * g z) z →
      HasDerivAt l b z → HasDerivAt (ulL g l · v) (b * (g z ^ n * l z ^ j)) z := by
  rcases eq_or_ne n 0 with rfl | hn
  · let c : ℂ := (j + 1 : ℂ)⁻¹; have hj := Nat.cast_add_one_ne_zero (R := ℂ) j
    exact ⟨Finsupp.single (0, j + 1) c, fun _ h => by simp [h, zero_pow j.succ_ne_zero],
      fun _ _ _ _ _ hL => (((hL.pow (j + 1)).const_mul c).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by simp)).congr_deriv
        (by simp [c, Nat.cast_succ]; field_simp [hj])⟩
  · let c : ℂ := (n : ℂ)⁻¹; have hc : c * n = 1 := inv_mul_cancel₀ (Int.cast_ne_zero.mpr hn)
    have hdg {b z} (h0 : g z ≠ 0) (hg : HasDerivAt g (b * g z) z) : HasDerivAt (g · ^ n)
        (n * b * g z ^ n) z := ((hasDerivAt_zpow n (g z) (Or.inl h0)).comp z hg).congr_deriv
      (by rw [mul_assoc, mul_left_comm _ b, ← zpow_add_one₀ h0, sub_add_cancel]; ring)
    induction j with
    | zero => exact ⟨Finsupp.single (n, 0) c - Finsupp.single (0, 0) (c * g 0 ^ n),
        fun _ _ => by simp, fun _ b z h0 hg _ => ((((hdg h0 hg).const_mul c).sub_const
          (c * g 0 ^ n)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)).congr_deriv
          (by rw [pow_zero, mul_one]; linear_combination b * g z ^ n * hc)⟩
    | succ j ih =>
      obtain ⟨v, hv0, hvd⟩ := ih; let d : ℂ := -((j + 1 : ℂ) * c)
      exact ⟨d • v + Finsupp.single (n, j + 1) c,
        fun l h => by simp [hv0 l h, h, zero_pow j.succ_ne_zero],
        fun l b z h0 hg hL => ((((hvd l h0 hg hL).const_mul d).add (((hdg h0 hg).const_mul c).mul
          (hL.pow (j + 1)))).congr_of_eventuallyEq (Eventually.of_forall fun _ =>
            by simp [mul_assoc])).congr_deriv (by
          simp only [d, Nat.add_sub_cancel, Nat.cast_succ, Pi.pow_apply, pow_succ (l z) j]
          linear_combination b * g z ^ n * l z ^ (j + 1) * hc)⟩

/-- Every Picard iterate of single-pole `y' = (A(t) + B(t)y)/(t - p)^N` (`p ≠ 0`) is elementary. -/
theorem linear_single_pole_elementary (A B : ℂ[X]) {p : ℂ} (hp : p ≠ 0) (N : ℕ)
    {φ : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq
      (fun q => eval q.1 A / (q.1 - p) ^ N + (eval q.1 B / (q.1 - p) ^ N) * q.2) φ) :
    ∀ k : ℕ, IsElementaryAt (φ k) 0 := by
  let sp := ulL (· - p) fun x => log (1 - x / p)
  suffices ∀ k, ∃ u, φ k =ᶠ[𝓝 0] (sp · u) from fun k => let ⟨u, hu⟩ := this k
    (IsElementaryAt.finset_sum u.support _ 0 fun e _ => (IsElementaryAt.const _ 0).mul
      ((zpow_isElem (X - C p) (by simp) (by simpa using hp) e.1).mul
        (IsElementaryAt.log_one_sub_div.pow e.2))).congr hu.symm
  have hpol (R : ℂ[X]) : ∃ u, (fun x => eval x R / (x - p) ^ N) =ᶠ[𝓝 0] (sp · u) :=
    let Rt := R.comp (X + C p)
    ⟨∑ k ∈ Finset.range (Rt.natDegree + 1), Finsupp.single ((k : ℤ) - N, 0) (Rt.coeff k),
      (eventually_ne_nhds hp.symm).mono fun x hx => by
        dsimp only; rw [show eval x R = eval (x - p) Rt by simp [Rt, eval_comp]]
        conv_lhs => arg 1; rw [as_sum_range_C_mul_X_pow Rt]
        simp [sp, eval_finsetSum, Finset.sum_div, map_sum, zpow_sub₀ (sub_ne_zero.mpr hx),
          mul_div_assoc]⟩
  choose pr hpr0 hprd using fun e : ℤ × ℕ => ulL_prim (· - p) (e.1 + 1) e.2
  refine Nat.rec ⟨0, hφ.1.trans (by simp [sp])⟩ fun k ⟨uk, huk⟩ => ?_
  obtain ⟨uA, huA⟩ := hpol A; obtain ⟨uB, huB⟩ := hpol B
  let w := uA + uB.sum fun e₁ c₁ => uk.sum fun e₂ c₂ => Finsupp.single (e₁ + e₂) (c₁ * c₂)
  refine ⟨w.sum fun e c => c • pr e, eventuallyEq_of_hasDerivAt_eq ((hφ.2 k).1.trans
    (by simp [sp, Finsupp.sum, hpr0 _ (fun x => log (1 - x / p)) (by simp)])) (hφ.2 k).2 ?_⟩
  filter_upwards [huA, huB, huk, Metric.ball_mem_nhds (0 : ℂ) (norm_pos_iff.mpr hp)]
    with z hA hB hk hzb
  rw [Metric.mem_ball, dist_zero_right] at hzb
  have hz : z - p ≠ 0 := fun e => hzb.ne (sub_eq_zero.mp e ▸ rfl)
  refine (((HasDerivAt.fun_sum (u := w.support) fun e _ => ((hprd e _ hz
    (((hasDerivAt_id z).sub_const p).congr_deriv (inv_mul_cancel₀ hz).symm)
    (hasDerivAt_log_one_sub_zero hzb).1).congr_deriv (by
      rw [zpow_add_one₀ hz, mul_comm ((z - p) ^ e.1), ← mul_assoc, inv_mul_cancel_left₀ hz])
      ).const_mul (w e))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => by simp [sp, Finsupp.sum])).congr_deriv ?_
  change sp z w = _; simp only [sp, w, hA, hB, hk, map_add, Finsupp.sum, map_sum,
    Finsupp.linearCombination_single, smul_eq_mul]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul_sum, Prod.fst_add,
    Prod.snd_add, zpow_add₀ hz, pow_add]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
private noncomputable abbrev tpL := ulL fun x : ℂ => 1 - x ^ 2
private lemma two_pole_odd_forms (a : ℂ[X]) (hodd : ∀ t : ℂ, eval (-t) a = -eval t a) :
    ∃ u : ℕ → (ℤ × ℕ) →₀ ℂ, u 0 = 0 ∧ (∀ k, tpL 0 0 (u k) = 0) ∧
      ∀ k (l : ℂ → ℂ) z, z ^ 2 - 1 ≠ 0 → HasDerivAt l (2 * z / (z ^ 2 - 1)) z →
        HasDerivAt (tpL l · (u (k + 1))) (eval z a + 2 * z / (z ^ 2 - 1) * tpL l z (u k)) z := by
  classical
  let P := intPoly a
  let Q : ℂ[X] := ∑ k ∈ Finset.range (a.natDegree + 1),
    if Odd k then C (a.coeff k / (k + 1 : ℂ)) * (1 - X) ^ ((k + 1) / 2) else 0
  have hQ : P = Q.comp (1 - X ^ 2) := by
    have hcn (k : ℕ) : (a.comp (-X)).coeff k = (-1) ^ k * a.coeff k := by
      conv_lhs => arg 1; rw [as_sum_range_C_mul_X_pow a]
      simp only [sum_comp, mul_comp, pow_comp, C_comp, X_comp, finsetSum_coeff,
        show ∀ i, (-X : ℂ[X]) ^ i = C ((-1) ^ i) * X ^ i from fun i => by
          rw [show (-X : ℂ[X]) = C (-1) * X by simp, mul_pow, ← map_pow],
        ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
        Nat.lt_succ_iff]
      split_ifs with h; exacts [mul_comm _ _, by simp [coeff_eq_zero_of_natDegree_lt (not_le.mp h)]]
    have hao := poly_eq_of_ae ∅ (P := a.comp (-X)) (Q := -a) fun t _ => by simp [eval_comp, hodd t]
    simp only [P, Q, intPoly, sum_comp, ← C_mul_X_pow_eq_monomial]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : Odd k
    · obtain ⟨r, rfl⟩ := hk; rw [if_pos ⟨r, rfl⟩, mul_comp, C_comp, pow_comp, sub_comp, one_comp,
        X_comp, sub_sub_cancel, ← pow_mul, show 2 * ((2 * r + 1 + 1) / 2) = 2 * r + 1 + 1 by omega]
    · have h := (hcn k).symm.trans (congrArg (·.coeff k) hao)
      rw [(Nat.not_odd_iff_even.mp hk).neg_one_pow, one_mul, coeff_neg] at h
      simp [hk, show a.coeff k = 0 by linear_combination h / 2]
  let ua : (ℤ × ℕ) →₀ ℂ :=
    ∑ r ∈ Finset.range (Q.natDegree + 1), Finsupp.single ((r : ℤ), 0) (Q.coeff r)
  have hua (l : ℂ → ℂ) (x : ℂ) : tpL l x ua = eval x P := by
    rw [hQ, eval_comp]; conv_rhs => rw [as_sum_range_C_mul_X_pow Q]
    simp [ua, map_sum, eval_finsetSum]
  choose pr hpr0 hprd using fun e : ℤ × ℕ => ulL_prim (fun x => 1 - x ^ 2) e.1 e.2
  let u : ℕ → (ℤ × ℕ) →₀ ℂ := Nat.rec 0 fun _ v => ua + v.sum fun e c => c • pr e
  refine ⟨u, rfl, Nat.rec (by simp [u]) fun _ _ =>
    by simp [u, P, hua 0 0, intPoly_eval_zero, Finsupp.sum, hpr0 _ 0 rfl], fun k l z hsq hL => ?_⟩
  refine (((P.hasDerivAt z).add (HasDerivAt.fun_sum (u := (u k).support) fun e _ =>
    (hprd e l (fun h => hsq (by linear_combination -h))
      (((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).pow 2)).congr_deriv
        (by simp only [id_eq]; field_simp [hsq]; ring)) hL).const_mul (u k e))
    ).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [u, map_add, hua, Finsupp.sum])
    ).congr_deriv ?_
  simp only [P, derivative_intPoly, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
    Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
private lemma sq_sub_one_ne {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) : z ^ 2 - 1 ≠ 0 := fun h =>
  (mul_eq_zero.mp (show (z - 1) * (z + 1) = 0 by linear_combination h)).elim
    (h1 ∘ sub_eq_zero.mp) (h2 ∘ eq_neg_of_add_eq_zero_left)
private lemma hasDerivAt_log_pm {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun x => log (1 - x)) (z - 1)⁻¹ z ∧ HasDerivAt (fun x => log (1 + x)) (z + 1)⁻¹ z ∧
      z ^ 2 - 1 ≠ 0 ∧ HasDerivAt (fun x => log (1 - x) + log (1 + x)) (2 * z / (z ^ 2 - 1)) z := by
  have h1 := by simpa using (hasDerivAt_log_one_sub_zero (p := 1) (by simpa using hz)).1
  have h2 := by simpa [div_neg, sub_neg_eq_add] using
    (hasDerivAt_log_one_sub_zero (p := -1) (by simpa using hz)).1
  have h1' : z - 1 ≠ 0 := sub_ne_zero.mpr fun e => hz.ne (by simp [e])
  have h2' : z + 1 ≠ 0 := fun e => hz.ne (by simp [eq_neg_of_add_eq_zero_left e])
  exact ⟨h1, h2, by rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]; exact mul_ne_zero h1' h2',
    (h1.add h2).congr_deriv (by rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]; field_simp; ring)⟩
private lemma log_pm_isElem :
    IsElementaryAt (fun x => log (1 - x)) 0 ∧ IsElementaryAt (fun x => log (1 + x)) 0 :=
  ⟨by simpa using IsElementaryAt.log_one_sub_div (p := 1),
   by simpa [div_neg, sub_neg_eq_add] using IsElementaryAt.log_one_sub_div (p := -1)⟩
private lemma tpL_isElem (u : (ℤ × ℕ) →₀ ℂ) :
    IsElementaryAt (tpL (fun x => log (1 - x) + log (1 + x)) · u) 0 :=
  IsElementaryAt.finset_sum u.support _ 0 fun e _ => (IsElementaryAt.const _ 0).mul
    ((zpow_isElem (1 - X ^ 2) (by simp) (by norm_num) e.1).mul
      ((log_pm_isElem.1.add log_pm_isElem.2).pow e.2))
private lemma sq_sub_one_dvd {P : ℂ[X]} (h1 : eval (1 : ℂ) P = 0) (h2 : eval (-1 : ℂ) P = 0) :
    X ^ 2 - 1 ∣ P :=
  let ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr h1
  let ⟨R, hR⟩ := dvd_iff_isRoot.mpr (show IsRoot Q (-1) from
    (mul_eq_zero.mp (by simpa [hQ] using h2)).resolve_left (by norm_num))
  ⟨R, by rw [hQ, hR, C_1, map_neg, C_1]; ring⟩
private lemma poly_eq_of_deriv {F : Type*} [Field F] [CharZero F] {P Q : F[X]}
    (hd : derivative P = derivative Q) (h0 : eval (0 : F) P = eval (0 : F) Q) : P = Q := by
  have h := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp
    (show derivative (P - Q) = 0 by rw [derivative_sub, hd, sub_self]))
  exact sub_eq_zero.mp (by rwa [coeff_zero_eq_eval_zero, eval_sub, h0, sub_self, C_0] at h)
private lemma poly_odd_of_deriv_even {P : ℂ[X]} (h0 : eval (0 : ℂ) P = 0)
    (he : ∀ t : ℂ, t ≠ 1 → t ≠ -1 → eval (-t) (derivative P) = eval t (derivative P)) (t : ℂ) :
    eval (-t) P = -eval t P := by
  simpa [eval_comp] using congrArg (eval t) (poly_eq_of_deriv (P := P.comp (-X)) (Q := -P)
    (poly_eq_of_ae {1, -1} fun z hz => let ⟨h1, h2⟩ : z ≠ 1 ∧ z ≠ -1 := by simpa [not_or] using hz
      by simp [derivative_comp, eval_comp, he z h1 h2]) (by simp [eval_comp, h0]))
private noncomputable def twoPoleOp (P : ℂ[X]) : ℂ[X] := intPoly (2 * X * (P /ₘ (X ^ 2 - 1)))
private lemma twoPoleOp_props {P : ℂ[X]} (ho : ∀ t : ℂ, eval (-t) P = -eval t P)
    (h1 : eval (1 : ℂ) P = 0) :
    derivative (twoPoleOp P) * (X ^ 2 - 1) = 2 * X * P ∧ eval (0 : ℂ) (twoPoleOp P) = 0 ∧
      (∀ t : ℂ, eval (-t) (twoPoleOp P) = -eval t (twoPoleOp P)) ∧
      (P ≠ 0 → twoPoleOp P ≠ 0 ∧ (twoPoleOp P).natDegree ≤ P.natDegree ∧
        ∀ s, X ^ s ∣ P → X ^ (s + 2) ∣ twoPoleOp P) := by
  obtain ⟨R, hf⟩ := sq_sub_one_dvd h1 (by simp [ho 1, h1])
  have hm : (X ^ 2 - 1 : ℂ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℂ) two_ne_zero
  have hdv : P /ₘ (X ^ 2 - 1) = R := hf ▸ mul_divByMonic_cancel_left R hm
  have hdr : derivative (twoPoleOp P) = 2 * X * R := by simp [twoPoleOp, hdv, derivative_intPoly]
  refine ⟨by rw [hdr, hf]; ring, intPoly_eval_zero _, poly_odd_of_deriv_even (intPoly_eval_zero _)
    fun t h1' h2' => ?_, fun hP => ?_⟩
  · have a := congrArg (eval (-t)) hf; have b := congrArg (eval t) hf
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, neg_sq] at a b
    simp [hdr, show eval (-t) R = -eval t R from mul_left_cancel₀ (sq_sub_one_ne h1' h2')
      (by linear_combination -a + ho t - b)]
  · have hR : R ≠ 0 := fun h => hP (by simp [hf, h])
    have hdP : P.natDegree = R.natDegree + 2 := by
      rw [hf, natDegree_mul hm.ne_zero hR, show (X ^ 2 - 1 : ℂ[X]) = X ^ 2 - C 1 by simp,
        natDegree_X_pow_sub_C, add_comm]
    have hd2 : (2 * X * R).natDegree ≤ R.natDegree + 1 := natDegree_mul_le.trans
      (by rw [← C_ofNat, natDegree_C_mul two_ne_zero, natDegree_X, add_comm])
    refine ⟨fun h => by simpa [h, X_ne_zero, hR] using hdr.symm, by
      rw [twoPoleOp, hdv]; exact (natDegree_sum_le _ _).trans (Finset.sup_le fun _ h =>
        (natDegree_monomial_le (a := _)).trans (by have := Finset.mem_range.mp h; omega)),
      fun s hs => ?_⟩
    obtain ⟨U, hU⟩ : X ^ s ∣ R := (((irreducible_X (R := ℂ)).coprime_iff_not_dvd (n := X ^ 2 - 1)
      |>.mpr fun ⟨_, e⟩ => by simpa using congrArg (eval 0) e).pow_left).dvd_of_dvd_mul_left
      (hf ▸ hs)
    rw [twoPoleOp, hdv, intPoly]; refine Finset.dvd_sum fun k _ => ?_
    by_cases h : k < s + 1
    · rw [show 2 * X * R = 2 * U * X ^ (s + 1) by rw [hU]; ring, coeff_mul_X_pow',
        if_neg (by omega)]; simp
    · rw [← C_mul_X_pow_eq_monomial]; exact (pow_dvd_pow X (by omega)).mul_left _
private lemma two_pole_two_log_absurd {w c : ℂ} (hc : c ≠ 0) {l : ℂ → ℂ → ℂ} {h E : ℂ → ℂ}
    (hw1 : w ≠ 1) (hw2 : w ≠ -1) (h1a : AnalyticAt ℂ (l 1) w) (h2a : AnalyticAt ℂ (l (-1)) w)
    (h1d : ∀ᶠ z in 𝓝 w, HasDerivAt (l 1) (z - 1)⁻¹ z)
    (h2d : ∀ᶠ z in 𝓝 w, HasDerivAt (l (-1)) (z - -1)⁻¹ z)
    (hha : AnalyticAt ℂ h w) (hEa : AnalyticAt ℂ E w)
    (hEK : toMero w E ∈ adjSub (adjSub (ratSubfield w) (toMero w (l 1))) (toMero w (l (-1))))
    (hdiff : ∀ᶠ z in 𝓝 w, HasDerivAt (fun x => h x - E x) (-2 * c / (z - 1) * l (-1) z) z)
    {L : Subfield (MeroGerm w)} (hLtow : IsElemTower (meroDeriv w) (ratSubfield w) L)
    (hhL : toMero w h ∈ L) : False := by
  have hD := meroDeriv_isFieldDeriv w; have h1m1 : (1 : ℂ) ≠ -1 := by norm_num
  let K₀ := ratSubfield w; let t₁ := toMero w (l 1); let t₂ := toMero w (l (-1))
  let K₁ := adjSub K₀ t₁; let K₂ := adjSub K₁ t₂
  let df (p : ℂ) := toMero w (fun _ => (1 : ℂ)) / toMero w (· - p)
  have hd (p) : df p ∈ K₀ := res_mem_rat w 1 p
  have ht₁ := meroDeriv_log_at hw1 h1a h1d; have ht₂ := meroDeriv_log_at hw2 h2a h2d
  have hK₁ := adjLog_isDiff hD (ratSubfield_isDiffSubfield w) (hd 1) ht₁
  have hK₂ := adjLog_isDiff hD hK₁ (le_adj (hd (-1))) ht₂
  have hno₁ := (iter_log_no_deriv w {1} (by simp [hw1]) l (by simpa using ⟨h1a, h1d⟩)).2
  have hn1 {α : ℂ} (hα : α ≠ 0) : ¬ ∃ y ∈ K₁, meroDeriv w y = cM w α * df (-1) := fun ⟨y, hy, he⟩ =>
    hα <| hno₁ {-1} (fun _ => α) (by simp [h1m1]) ⟨y,
      by simpa [K₁, K₀, t₁, logSubfield, adjSub] using hy,
      by simpa [df, cM_apply, toMero_one, div_eq_mul_inv] using he⟩ (-1) (by simp)
  let a₁ := cM w (-2 * c) * df 1; have ha₁ : a₁ ∈ K₁ := le_adj (K₀.mul_mem (cM_mem w _) (hd 1))
  have hdhe : meroDeriv w (toMero w h) = a₁ * t₂ + meroDeriv w (toMero w E) := by
    have h1 := meroDeriv_toMero_of_hasDerivAt (hha.fun_sub hEa) hdiff
    have hs : AnalyticAt ℂ (· - 1) w := analyticAt_id.fun_sub analyticAt_const
    rw [toMero_sub hha hEa, hD.map_sub, toMero_mul (analyticAt_const.fun_div hs
      (sub_ne_zero.mpr hw1)) h2a, toMero_div analyticAt_const hs (sub_ne_zero.mpr hw1)] at h1
    exact eq_add_of_sub_eq (by simpa [a₁, df, t₂, cM_apply, toMero_one, div_eq_mul_inv] using h1)
  have hgK : a₁ * t₂ ∈ K₂ := K₂.mul_mem (le_adj ha₁) mem_adj
  obtain ⟨γ₂, q₁, hq₁, ha₁e, hf1⟩ := adjLog_deg1 le_adj hK₁ (le_adj (hd (-1))) ht₂
    (fun x => hn1 one_ne_zero (by simpa using x)) ha₁ K₁.zero_mem (g := ⟨_, hgK⟩) (add_zero _).symm
    (by convert hasLiouvilleForm_sub_deriv (hD.restrict hK₂) (v := ⟨_, hEK⟩)
          (hasLiouvilleForm_of_elem_primitive hD (ratSubfield_const w) (le_adj.trans le_adj) hK₂
            hLtow (K₂.add_mem hgK (hK₂ _ hEK)) hhL hdhe) using 1
        exact Subtype.ext (add_sub_cancel_right _ _).symm)
  have hqd : meroDeriv w (q₁ + cM w (2 * c) * t₁) = cM w (-2 * γ₂) * df (-1) := by
    rw [hD.1, hD.2, meroDeriv_cM, zero_mul, zero_add, ht₁]
    simp only [a₁, neg_mul, map_neg] at ha₁e ⊢; linear_combination -ha₁e
  have hγ₂ : γ₂ = 0 := by_contra fun x => hn1 (mul_ne_zero (by norm_num) x)
    ⟨_, K₁.add_mem hq₁ (K₁.mul_mem (le_adj (cM_mem w _)) mem_adj), hqd⟩
  obtain ⟨γ₁, hγ₁⟩ := (meroDeriv_eq_zero_iff w _).mp (by simpa [hγ₂] using hqd)
  obtain ⟨δ, rq, hrq, hbe, _⟩ := adjLog_deg1 le_rfl (ratSubfield_isDiffSubfield w) (hd 1) ht₁
    (fun x => rat_no_deriv_of_nonzero_res w {1} 1 (p₀ := 1) (by simp) one_ne_zero
      (by simpa [df] using x))
    (K₀.mul_mem (cM_mem w (2 * c)) (hd (-1))) (K₀.neg_mem (K₀.mul_mem (cM_mem w γ₁) (hd (-1))))
    (by change (0 : MeroGerm w) - q₁ * _ = _
        rw [zero_sub, eq_sub_of_add_eq hγ₁, ← cM_apply, map_mul, map_ofNat]; dsimp [t₁]; ring) hf1
  refine rat_no_deriv_of_nonzero_res w {1, -1} (fun p => if p = -1 then 2 * c else -2 * δ)
    (p₀ := -1) (by simp) (by simp [hc]) ⟨rq, hrq, ?_⟩
  rw [Finset.sum_pair h1m1, if_neg h1m1, if_pos rfl, neg_mul, ← cM_apply, map_neg]
  simp only [cM_apply, df, toMero_one, mul_one_div] at hbe ⊢; linear_combination -hbe
private lemma two_pole_even_threshold (ao ae : ℂ[X]) (hodd : ∀ t : ℂ, eval (-t) ao = -eval t ao)
    (heven : ∀ t : ℂ, eval (-t) ae = eval t ae) {m₀ : ℕ}
    (hprev : ∀ j < m₀, eval (1 : ℂ) (twoPoleOp^[j] (intPoly ae)) = 0)
    (hhit : eval (1 : ℂ) (twoPoleOp^[m₀] (intPoly ae)) ≠ 0) {φ : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq (fun p => eval p.1 (ao + ae) + (2 * p.1 / (p.1 ^ 2 - 1)) * p.2) φ) :
    (∀ k < m₀ + 3, IsElementaryAt (φ k) 0) ∧ ∀ m ≥ m₀ + 3, ¬ IsLiouvilleElementary (φ m) := by
  let P₁ := intPoly ae; let bfn (t : ℂ) := 2 * t / (t ^ 2 - 1)
  have hit : ∀ j ≤ m₀, eval (0 : ℂ) (twoPoleOp^[j] P₁) = 0 ∧
      (∀ t, eval (-t) (twoPoleOp^[j] P₁) = -eval t (twoPoleOp^[j] P₁)) ∧
      (j < m₀ → ∀ z, z ^ 2 - 1 ≠ 0 →
        eval z (derivative (twoPoleOp^[j + 1] P₁)) = bfn z * eval z (twoPoleOp^[j] P₁)) := by
    have hd {P} (o : ∀ t, eval (-t) P = -eval t P) (h : eval 1 P = 0) (z) (s : z ^ 2 - 1 ≠ 0) :
        eval z (derivative (twoPoleOp P)) = bfn z * eval z P := by
      rw [div_mul_eq_mul_div, eq_div_iff s]; simpa using congrArg (eval z) (twoPoleOp_props o h).1
    have o0 := poly_odd_of_deriv_even (intPoly_eval_zero ae) fun t _ _ =>
      by simp [derivative_intPoly, heven t]
    refine Nat.rec (fun _ => ⟨intPoly_eval_zero _, o0, fun h => hd o0 (hprev 0 h)⟩) fun j ih _ => ?_
    obtain ⟨_, h0, ho, _⟩ := twoPoleOp_props (ih (by omega)).2.1 (hprev j (by omega))
    simpa only [Function.iterate_succ_apply'] using ⟨h0, ho, fun h =>
      hd ho (by simpa only [Function.iterate_succ_apply'] using hprev (j + 1) h)⟩
  obtain ⟨uo, huo0, huoz, huod⟩ := two_pole_odd_forms ao hodd
  let Lpm (x : ℂ) := log (1 - x) + log (1 + x); let hb1 := Metric.ball_mem_nhds (0 : ℂ) one_pos
  let φe (k : ℕ) (x : ℂ) := φ k x - tpL Lpm x (uo k)
  have hφe : IsPicardSeq (fun p => eval p.1 ae + bfn p.1 * p.2) φe :=
    ⟨hφ.1.mono fun _ h => by simp [φe, h, huo0], fun k => ⟨by
      simp [φe, (hφ.2 k).1, show tpL Lpm 0 = tpL 0 0 by ext; simp [Lpm], huoz], by
      filter_upwards [(hφ.2 k).2, hb1] with z h1 hzb
      obtain ⟨_, _, hs, hL⟩ := hasDerivAt_log_pm (by simpa using hzb)
      exact (h1.sub (huod k Lpm z hs hL)).congr_deriv (by simp [φe, eval_add]; ring)⟩⟩
  let Qs (m : ℕ) := ∑ j ∈ Finset.range (m + 1), twoPoleOp^[j] P₁
  have hQs0 {m} (hm : m ≤ m₀) : eval (0 : ℂ) (Qs m) = 0 := by
    rw [eval_finsetSum]; exact Finset.sum_eq_zero fun j h =>
      (hit j (by have := Finset.mem_range.mp h; omega)).1
  have hQsd {m} (hm : m ≤ m₀) {z} (hs : z ^ 2 - 1 ≠ 0) : eval z (derivative (Qs m)) =
      eval z ae + bfn z * ∑ j ∈ Finset.range m, eval z (twoPoleOp^[j] P₁) := by
    simp only [Qs, Finset.sum_range_succ' _ m, derivative_add, derivative_sum, eval_add,
      eval_finsetSum, Function.iterate_zero_apply, P₁, derivative_intPoly, Finset.mul_sum,
      add_comm _ (eval z ae)]
    exact congrArg _ (Finset.sum_congr rfl fun j h =>
      have := Finset.mem_range.mp h; (hit j (by omega)).2.2 (by omega) z hs)
  have hφp : ∀ m ≤ m₀, φe (m + 1) =ᶠ[𝓝 0] (eval · (Qs m)) := Nat.rec
    (fun _ => eventuallyEq_of_hasDerivAt_eq ((hφe.2 0).1.trans (hQs0 (Nat.zero_le _)).symm)
      (hφe.2 0).2 (hφe.1.mono fun z h =>
        by simpa [Qs, P₁, derivative_intPoly, h] using P₁.hasDerivAt z))
    fun m ih hm => eventuallyEq_of_hasDerivAt_eq ((hφe.2 _).1.trans (hQs0 hm).symm) (hφe.2 _).2 <|
      by filter_upwards [ih (by omega), hb1] with z h b
         exact ((Qs _).hasDerivAt z).congr_deriv
           (by rw [hQsd hm (hasDerivAt_log_pm (by simpa using b)).2.2.1, h, eval_finsetSum])
  let Rm := twoPoleOp^[m₀] P₁; let c := eval (1 : ℂ) Rm
  obtain ⟨W₀, hW₀⟩ := sq_sub_one_dvd (P := Rm - C c * X) (by simp [c])
    (by simp [Rm, c, (hit m₀ le_rfl).2.1 1])
  let B₂ := Qs m₀ + intPoly (2 * X * W₀ + C (2 * c))
  have hB₂ : φe (m₀ + 2) =ᶠ[𝓝 0] fun x => eval x B₂ + c * log (1 - x) - c * log (1 + x) :=
    eventuallyEq_of_hasDerivAt_eq ((hφe.2 _).1.trans (by simp [B₂, hQs0 le_rfl, intPoly_eval_zero]))
      (hφe.2 _).2 <| by
        filter_upwards [hφp m₀ le_rfl, hb1] with z hz hzb
        obtain ⟨hl1, hl2, hsq, _⟩ := hasDerivAt_log_pm (by simpa using hzb)
        refine (((B₂.hasDerivAt z).add (hl1.const_mul c)).sub (hl2.const_mul c)).congr_deriv ?_
        rw [hz, show B₂ = _ from rfl, derivative_add, derivative_intPoly, eval_add,
          hQsd le_rfl hsq]; simp only [Qs, eval_finsetSum, Finset.sum_range_succ, Rm, mul_add, bfn,
          eval_mul, eval_ofNat, eval_X, eval_C, eval_add,
          eq_add_of_sub_eq (by simpa using congrArg (eval z) hW₀ : eval z Rm - _ = _)]
        rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring] at hsq ⊢
        field_simp [(mul_ne_zero_iff.mp hsq).1, (mul_ne_zero_iff.mp hsq).2]; ring
  refine ⟨fun k hk => ((tpL_isElem (uo k)).add (h := φe k) ?_).congr
    (Eventually.of_forall fun _ => by simp [φe, Lpm]), ?_⟩
  · rcases k with _ | k; · exact (IsElementaryAt.const 0 0).congr hφe.1.symm
    rcases (Nat.le_of_lt_succ (by omega : k < m₀ + 2)).eq_or_lt with rfl | _
    · exact (((IsElementaryAt.poly B₂ 0).add ((IsElementaryAt.const c 0).mul log_pm_isElem.1)).sub
        ((IsElementaryAt.const c 0).mul log_pm_isElem.2)).congr hB₂.symm
    · exact (IsElementaryAt.poly (Qs k) 0).congr (hφp k (by omega)).symm
  let Fs : Finset ℂ := {1, -1}; have h0F : (0 : ℂ) ∉ Fs := by simp [Fs]
  have h1F : (1 : ℂ) ∈ Fs := by simp [Fs]
  have h2F : (-1 : ℂ) ∈ Fs := by simp [Fs]
  have hmF {z} (hz : z ∉ Fs) : z ≠ 1 ∧ z ≠ -1 := by simpa [Fs, not_or] using hz
  have hsqF {z} (hz : z ∉ Fs) := sq_sub_one_ne (hmF hz).1 (hmF hz).2
  refine picard_linear_nonelementary_irreversible (b := bfn) (F := Fs) h0F
    (fun z _ => isElementaryAt_isLiouvilleAt (IsElementaryAt.poly _ z))
    (fun z hz => isElementaryAt_isLiouvilleAt (((IsElementaryAt.poly (2 * X) z).div
      (IsElementaryAt.poly (X ^ 2 - 1) z) (by simpa using hsqF hz)).congr
      (Eventually.of_forall fun _ => by simp [bfn])))
    ⟨2, by norm_num [Fs], by norm_num [bfn]⟩ hφ fun hLE => ?_
  obtain ⟨h, hheq, U, hUo, hUc, h0U, hhan, w, hwU, hwF, _, L, hLtow, hhL⟩ :=
    isLiouvilleElementary_avoid_finset hLE Fs
  have hU'o : IsOpen (U \ Fs) := hUo.sdiff Fs.finite_toSet.isClosed
  let Φ (z : ℂ) (v : ℂ → ℂ) := deriv h z - (eval z (ao + ae) + bfn z *
    (tpL (fun _ => v 1 + v (-1)) z (uo (m₀ + 2)) + (eval z B₂ + c * v 1 - c * v (-1))))
  obtain ⟨l, hl, hrel⟩ := analytic_continue_log_rel hU'o (isPreconnected_sdiff_finset hUo hUc Fs)
    ⟨h0U, h0F⟩ Fs h0F Φ (fun _ _ _ hv => by simp only [Φ, hv 1 h1F, hv (-1) h2F])
    (fun l hV ha z hz => by
      have h1 := ha 1 h1F z hz; have h2 := ha (-1) h2F z hz; have hsq := hsqF (hV hz).2
      have hzp : ∀ n : ℤ, AnalyticAt ℂ (fun x => (1 - x ^ 2) ^ n) z
        | .ofNat k => (analyticAt_const.sub (analyticAt_id.pow 2)).pow k
        | .negSucc k => ((analyticAt_const.sub (analyticAt_id.pow 2)).pow _).inv
            (pow_ne_zero _ fun e : 1 - z ^ 2 = 0 => hsq (by linear_combination -e))
      exact (hhan z (hV hz).1.1).deriv.sub <| (poly_analyticAt _ z).add <|
        (((poly_analyticAt (2 * X) z).div (poly_analyticAt (X ^ 2 - 1) z) (by simpa using hsq)
          ).congr (Eventually.of_forall fun _ => by simp [bfn])).mul <|
          (analyticAt_fsum _ fun e _ => analyticAt_const.mul ((hzp e.1).mul ((h1.add h2).pow _))
            ).add (((poly_analyticAt _ z).add (analyticAt_const.mul h1)).sub
              (analyticAt_const.mul h2)))
    (by filter_upwards [hheq.deriv, (hφ.2 (m₀ + 2)).2, hB₂] with z hdh hdφ hfe
        simp [Φ, hdh, hdφ.deriv, eq_add_of_sub_eq' hfe, Lpm, div_neg, sub_neg_eq_add]; ring)
    ⟨hwU, hwF⟩ hwF
  obtain ⟨h1an, h1d⟩ := hl 1 h1F; obtain ⟨h2an, h2d⟩ := hl (-1) h2F
  let Rr := ae * (X ^ 2 - 1) + 2 * X * B₂
  let r₁ := eval (1 : ℂ) Rr / 2; let r₂ := eval (-1 : ℂ) Rr / -2
  obtain ⟨W, hW⟩ := sq_sub_one_dvd (P := Rr - C r₁ * (X + 1) - C r₂ * (X - 1))
    (by simp [r₁]; ring) (by simp [r₂]; ring)
  let K₂ := adjSub (adjSub (ratSubfield w) (toMero w (l 1))) (toMero w (l (-1)))
  let AM (g : ℂ → ℂ) := AnalyticAt ℂ g w ∧ toMero w g ∈ K₂
  have hm {f g} (a : AM f) (b : AM g) : AM fun x => f x * g x :=
    ⟨a.1.fun_mul b.1, (toMero_mul a.1 b.1).symm ▸ K₂.mul_mem a.2 b.2⟩
  have ha {f g} (a : AM f) (b : AM g) : AM fun x => f x + g x :=
    ⟨a.1.fun_add b.1, (toMero_add a.1 b.1).symm ▸ K₂.add_mem a.2 b.2⟩
  have hp {f} (a : AM f) (n : ℕ) : AM fun x => f x ^ n :=
    ⟨a.1.fun_pow n, (toMero_pow a.1 n).symm ▸ K₂.pow_mem a.2 n⟩
  have hcA (α) : AM fun _ => α := ⟨analyticAt_const, le_adj (le_adj (const_mem_ratSubfield w α))⟩
  have hP (P) : AM (eval · P) := ⟨poly_analyticAt P w, le_adj (le_adj (poly_mem_ratSubfield w P))⟩
  have h1A : AM (l 1) := ⟨h1an, le_adj mem_adj⟩; have h2A : AM (l (-1)) := ⟨h2an, mem_adj⟩
  have hq : AM fun x => 1 - x ^ 2 :=
    (show (fun x : ℂ => 1 - x ^ 2) = (eval · (1 - X ^ 2)) by ext; simp) ▸ hP _
  have hqz : ∀ n : ℤ, AM fun x => (1 - x ^ 2) ^ n
    | .ofNat k => hp hq k
    | .negSucc k =>
      have hn := pow_ne_zero (k + 1) fun e => hsqF hwF (by linear_combination -e)
      ⟨(hq.1.fun_pow _).inv hn, by
        simp_rw [zpow_negSucc]; rw [toMero_inv (hq.1.fun_pow _) hn]; exact K₂.inv_mem (hp hq _).2⟩
  have ht (e : ℤ × ℕ) := hm (hcA (uo (m₀ + 3) e)) (hm (hqz e.1) (hp (ha h1A h2A) e.2))
  let E (x : ℂ) := tpL (fun y => l 1 y + l (-1) y) x (uo (m₀ + 3)) + (eval x (intPoly W) +
    r₁ * l 1 x + r₂ * l (-1) x) + (c / 2 * (l 1 x + l (-1) x) ^ 2 - c * l (-1) x ^ 2)
  have hE : AM E := ha (ha ⟨analyticAt_fsum _ fun e _ => (ht e).1, (toMero_sum w _ _ fun e _ =>
      (ht e).1).symm ▸ K₂.sum_mem fun e _ => (ht e).2⟩
    (ha (ha (hP _) (hm (hcA r₁) h1A)) (hm (hcA r₂) h2A)))
    (by simpa only [sub_eq_add_neg, neg_mul] using
      ha (hm (hcA _) (hp (ha h1A h2A) 2)) (hm (hcA (-c)) (hp h2A 2)))
  refine two_pole_two_log_absurd hhit (hmF hwF).1 (hmF hwF).2 h1an h2an h1d h2d (hhan w hwU)
    hE.1 hE.2 ?_ hLtow hhL
  filter_upwards [hU'o.mem_nhds ⟨hwU, hwF⟩, hrel, h1d, h2d] with z hzU hrz d1 d2
  have hsq := hsqF hzU.2; have hf : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
  obtain ⟨z1, z2⟩ := mul_ne_zero_iff.mp (hf ▸ hsq)
  have d2' : HasDerivAt (l (-1)) (z + 1)⁻¹ z := by simpa [sub_neg_eq_add] using d2
  have d12 : HasDerivAt (fun y => l 1 y + l (-1) y) (bfn z) z :=
    (d1.add d2').congr_deriv (by simp only [bfn, hf]; field_simp; ring)
  refine ((hhan z hzU.1).differentiableAt.hasDerivAt.sub (((huod _ _ z hsq d12).add
    ((((intPoly W).hasDerivAt z).add (d1.const_mul r₁)).add (d2'.const_mul r₂))).add
    (((d12.pow 2).const_mul _).sub ((d2'.pow 2).const_mul c)))).congr_deriv ?_
  have hWz := congrArg (eval z) hW
  simp only [Rr, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, eval_ofNat,
    hf] at hWz
  rw [eq_of_sub_eq_zero hrz]; simp only [eval_add, derivative_intPoly, bfn, hf, Nat.cast_ofNat]
  field_simp; linear_combination hWz

/-- Picard iterates of `y' = a(t) + (2t/(t^2 - 1))y` are all elementary iff `a` is odd. -/
theorem linear_two_pole_parity_classification (a : ℂ[X]) {φ : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq (fun p => eval p.1 a + (2 * p.1 / (p.1 ^ 2 - 1)) * p.2) φ) :
    ((∀ k : ℕ, IsElementaryAt (φ k) 0) ↔ ∀ t : ℂ, eval (-t) a = -eval t a) ∧
    ((∀ k : ℕ, IsElementaryAnalytic (φ k)) ↔ ∀ t : ℂ, eval (-t) a = -eval t a) ∧
    ((∀ k : ℕ, IsLiouvilleElementary (φ k)) ↔ ∀ t : ℂ, eval (-t) a = -eval t a) ∧
    ((∀ k : ℕ, IsLiouvilleAt (φ k) 0) ↔ ∀ t : ℂ, eval (-t) a = -eval t a) ∧
    ((¬ ∀ t : ℂ, eval (-t) a = -eval t a) →
      ∃ n : ℕ, 3 ≤ n ∧ (∀ k < n, IsElementaryAt (φ k) 0) ∧
        (∀ m : ℕ, n ≤ m → ¬ IsLiouvilleElementary (φ m))) := by
  have hsuff (ho : ∀ t, eval (-t) a = -eval t a) : ∀ k, IsElementaryAt (φ k) 0 := by
    obtain ⟨u, h0, hz, hd⟩ := two_pole_odd_forms a ho
    let L (x : ℂ) := log (1 - x) + log (1 + x)
    refine fun k => (tpL_isElem (u k)).congr ((Nat.rec (hφ.1.trans (by simp [h0])) fun k ih =>
      eventuallyEq_of_hasDerivAt_eq ((hφ.2 k).1.trans (by
        rw [show tpL L 0 = tpL 0 0 by ext; simp [L], hz])) (hφ.2 k).2 <| by
        filter_upwards [ih, Metric.ball_mem_nhds (0 : ℂ) one_pos] with z h b
        obtain ⟨_, _, s, hL⟩ := hasDerivAt_log_pm (by simpa using b); exact h ▸ hd k L z s hL :
      ∀ k, φ k =ᶠ[𝓝 0] (tpL L · (u k))) k).symm
  have hnec (hno : ¬ ∀ t, eval (-t) a = -eval t a) :
      ∃ n ≥ 3, (∀ k < n, IsElementaryAt (φ k) 0) ∧ ∀ m ≥ n, ¬ IsLiouvilleElementary (φ m) := by
    classical
    let ae := C 2⁻¹ * (a + a.comp (-X)); let ao := C 2⁻¹ * (a - a.comp (-X)); let P := intPoly ae
    have hP : P ≠ 0 := fun h => hno fun t => by
      have h0 := congrArg (eval t) (by simpa [P, h] using (derivative_intPoly ae).symm)
      simp only [ae, eval_mul, eval_C, eval_add, eval_comp, eval_neg, eval_X, eval_zero] at h0
      linear_combination 2 * h0
    have hex : ∃ m, eval (1 : ℂ) (twoPoleOp^[m] P) ≠ 0 := by_contra fun ha => by
      push Not at ha
      obtain ⟨hn, _, hd, hv⟩ := (Nat.rec
        ⟨hP, poly_odd_of_deriv_even (intPoly_eval_zero ae) fun _ _ _ =>
          by simp [P, derivative_intPoly, ae, eval_comp, add_comm], le_rfl,
          by simpa using dvd_iff_isRoot.mpr (intPoly_eval_zero ae)⟩
        (fun m ⟨n, o, d, v⟩ => let ⟨_, _, o', h'⟩ := twoPoleOp_props o (ha m)
          let ⟨n', d', v'⟩ := h' n
          Function.iterate_succ_apply' twoPoleOp m P ▸ ⟨n', o', d'.trans d, v' _ v⟩) :
        ∀ m, (fun Q => Q ≠ 0 ∧ (∀ t, eval (-t) Q = -eval t Q) ∧ Q.natDegree ≤ P.natDegree ∧
          X ^ (2 * m + 1) ∣ Q) (twoPoleOp^[m] P)) P.natDegree
      have := natDegree_X_pow (R := ℂ) (2 * P.natDegree + 1) ▸ natDegree_le_of_dvd hv hn; omega
    obtain ⟨h1, h2⟩ := two_pole_even_threshold ao ae (fun _ => by simp [ao, eval_comp]; ring)
      (fun _ => by simp [ae, eval_comp, add_comm]) (fun _ h => not_not.mp (Nat.find_min hex h))
      (Nat.find_spec hex) ((show a = ao + ae by ext; simp [ao, ae, ← mul_add]; ring) ▸ hφ)
    exact ⟨Nat.find hex + 3, by omega, h1, h2⟩
  obtain ⟨e1, e2, e3, e4⟩ := elem_tfae hsuff fun h =>
    by_contra fun hn => let ⟨n, _, _, hp⟩ := hnec hn; hp n le_rfl (h n)
  exact ⟨e1, e2, e3, e4, hnec⟩

/-- For every `n ≥ 3`, some `a ∈ ℚ[t]` gives `y' = a(t) + (2t/(t^2 - 1))y` failure index `n`. -/
theorem linear_two_pole_rational_threshold :
    ∀ n : ℕ, 3 ≤ n →
      ∃ (a : ℚ[X]) (φ : ℕ → ℂ → ℂ),
        IsPicardSeq
          (fun p => eval p.1 (a.map (algebraMap ℚ ℂ)) + (2 * p.1 / (p.1 ^ 2 - 1)) * p.2) φ ∧
        (∀ k < n, IsElementaryAt (φ k) 0) ∧
        (∀ m : ℕ, n ≤ m → ¬ IsLiouvilleElementary (φ m)) := fun n hn => by
  let N := n - 3; let ι := algebraMap ℚ ℂ
  let bk (P : ℚ[X]) : ℚ[X] := (X ^ 2 - 1) * (C 2⁻¹ * (derivative P /ₘ X))
  have hmon : (X ^ 2 - 1 : ℂ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℂ) two_ne_zero
  have hdEv {P : ℚ[X]} (ho : P.comp (-X) = -P) : (derivative P).comp (-X) = derivative P := by
    simpa [derivative_comp] using congrArg derivative ho
  have hbk {P : ℚ[X]} {r : ℕ} (ho : P.comp (-X) = -P) (hd : X ^ (r + 2) ∣ P) :
      (bk P).comp (-X) = -bk P ∧ X ^ r ∣ bk P ∧ eval (1 : ℂ) ((bk P).map ι) = 0 ∧
      twoPoleOp ((bk P).map ι) = P.map ι := by
    obtain ⟨U, hU⟩ := hd; let S := X ^ r * (C (r + 2 : ℚ) * U + X * derivative U)
    have hX : derivative P = X * S := by
      rw [hU, derivative_mul, derivative_X_pow, pow_succ X (r + 1), pow_succ' X r]
      dsimp only [S]; push_cast; ring
    have hD : derivative P /ₘ X = S := by rw [hX, mul_divByMonic_cancel_left _ monic_X]
    have hSo : S.comp (-X) = -S := mul_left_cancel₀ X_ne_zero <| by
      have h := congrArg (·.comp (-X)) hX
      simp only [mul_comp, X_comp, hdEv ho] at h; linear_combination h - hX
    have hm : (bk P).map ι = (X ^ 2 - 1) * (C 2⁻¹ * S).map ι := by simp [bk, hD]
    refine ⟨by simp [bk, hD, mul_comp, sub_comp, pow_comp, hSo],
      dvd_mul_of_dvd_right ⟨C 2⁻¹ * (C (r + 2 : ℚ) * U + X * derivative U),
        by rw [hD]; dsimp only [S]; ring⟩ _, by simp [hm], poly_eq_of_deriv (by
        rw [twoPoleOp, hm, mul_divByMonic_cancel_left _ hmon, derivative_intPoly, derivative_map,
          hX, Polynomial.map_mul ι (p := C 2⁻¹), Polynomial.map_mul ι (p := X), map_C, map_X,
          show 2 * X * (C (ι 2⁻¹) * S.map ι) = 2 * C (ι 2⁻¹) * (X * S.map ι) by ring,
          show (2 : ℂ[X]) * C (ι 2⁻¹) = 1 by rw [← C_ofNat, ← C_mul]; norm_num, one_mul])
        (by rw [twoPoleOp, intPoly_eval_zero, ← map_zero ι, eval_map_algebraMap]
            simp [hU, zero_pow (by omega : r + 2 ≠ 0)])⟩
  let Q₀ : ℚ[X] := X ^ (2 * N + 1)
  have hch : ∀ k ≤ N, (bk^[k] Q₀).comp (-X) = -bk^[k] Q₀ ∧ X ^ (2 * (N - k) + 1) ∣ bk^[k] Q₀ ∧
      (1 ≤ k → eval (1 : ℂ) ((bk^[k] Q₀).map ι) = 0 ∧
        twoPoleOp ((bk^[k] Q₀).map ι) = (bk^[k - 1] Q₀).map ι) := Nat.rec
    (fun _ => ⟨by simp [Q₀, pow_succ, pow_mul], by simp [Q₀], fun h : 1 ≤ 0 => by omega⟩)
    fun k ih hk => by
      obtain ⟨ho, hd, _⟩ := ih (by omega)
      obtain ⟨h1, h2, h3, h4⟩ := hbk ho
        (by rwa [show 2 * (N - (k + 1)) + 1 + 2 = 2 * (N - k) + 1 by omega])
      rw [Function.iterate_succ_apply']; exact ⟨h1, h2, fun _ => ⟨h3, h4⟩⟩
  let a := derivative (bk^[N] Q₀)
  have hit : ∀ j ≤ N, twoPoleOp^[j] (intPoly (a.map ι)) = (bk^[N - j] Q₀).map ι := Nat.rec
    (fun _ => poly_eq_of_deriv (by simp [a, derivative_intPoly, derivative_map]) <| by
      obtain ⟨_, hU⟩ := (hch N le_rfl).2.1
      rw [Function.iterate_zero_apply, intPoly_eval_zero, Nat.sub_zero, ← map_zero ι,
        eval_map_algebraMap]; simp [hU])
    fun j ih hj => by rw [Function.iterate_succ_apply', ih (by omega),
      ((hch (N - j) (by omega)).2.2 (by omega)).2, show N - j - 1 = N - (j + 1) by omega]
  obtain ⟨⟨φ, hφ, _⟩, _⟩ := exists_unique_picardSeq (f := fun p : ℂ × ℂ =>
      eval p.1 (a.map ι) + 2 * p.1 / (p.1 ^ 2 - 1) * p.2)
    (((poly_analyticAt (a.map ι) 0).comp (f := Prod.fst) (x := (0, 0)) analyticAt_fst).fun_add
      (((analyticAt_const.fun_mul analyticAt_fst).fun_div ((analyticAt_fst.fun_pow 2).fun_sub
        analyticAt_const) (by norm_num)).fun_mul analyticAt_snd))
  obtain ⟨h1, h2⟩ := two_pole_even_threshold 0 (a.map ι) (by simp)
    (fun t => by
      simpa [a, map_comp, eval_comp] using congrArg (eval t ∘ map ι) (hdEv (hch N le_rfl).1))
    (fun j h => hit j h.le ▸ ((hch _ (by omega)).2.2 (by omega)).1)
    (by simp [hit N le_rfl, Q₀]) (by simpa using hφ)
  exact (show N + 3 = n by omega) ▸ ⟨a, φ, hφ, h1, h2⟩
private lemma rat_pole_obstruction (w : ℂ) {M : ℕ} (hM2 : 2 ≤ M) (a : ℕ → ℂ) (haM : a M ≠ 0) (γ : ℂ)
    {Aw Bw : ℂ[X]} (hAw : Aw ≠ 0) (hBw : Bw ≠ 0) (hcw : IsCoprime Aw Bw)
    (hdich : (∃ p, 2 ≤ Bw.rootMultiplicity p) ∨ Bw.natDegree < Aw.natDegree) (u : ℕ → MeroGerm w)
    (huM : u M = 0) (ha1 : cM w (a 1) =
      meroDeriv w (u 1) + toMero w (fun _ => γ) * (polyMeroHom w Aw / polyMeroHom w Bw))
    (haj : ∀ j ∈ Finset.Icc 1 (M - 1), cM w (a (j + 1)) =
      meroDeriv w (u (j + 1)) - j * (polyMeroHom w Aw / polyMeroHom w Bw) * u j) : False := by
  let nx (j : ℕ) (E F : ℂ[X]) (α : ℂ) :=
    let A := E * Bw; let B := C (j : ℂ) * F * Aw; derivative A * B - A * derivative B - B ^ 2 * C α
  have hgo (P : ℂ[X] → ℂ[X] → Prop) (h0 : P (C (-a M)) 1) (hFn : ∀ {E F}, P E F → F ≠ 0)
      (hi : ∀ (j) {E F}, j ≠ 0 → P E F → ∀ α, P (nx j E F α) ((C (j : ℂ) * F * Aw) ^ 2)) :
      ∃ E F, P E F ∧ -E * Bw = C γ * Aw * F := by
    have hr : ∀ d < M, ∃ E F, P E F ∧ meroDeriv w (u (M - d)) - cM w (a (M - d)) =
        polyMeroHom w E / polyMeroHom w F := Nat.rec
      (fun _ => ⟨_, _, h0, by simp [huM, (meroDeriv_isFieldDeriv w).map_zero]; rfl⟩)
      fun d ih hd => by
        obtain ⟨E, F, hP, hde⟩ := ih (by omega); set j := M - (d + 1)
        have hj : j ≠ 0 := by omega
        have hB := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hj)) (hFn hP)) hAw
        have huj : u j = polyMeroHom w (E * Bw) / polyMeroHom w (C (j : ℂ) * F * Aw) := by
          have hs : cM w j * (polyMeroHom w Aw / polyMeroHom w Bw) * u j =
              polyMeroHom w E / polyMeroHom w F := by
            rw [show M - d = j + 1 by omega] at hde; rw [cM_apply, ← toMero_natCast, ← hde]
            linear_combination haj j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [eq_div_iff (polyMeroHom_ne_zero w hB)]
          simp only [map_mul, polyMeroHom_C, ← cM_apply]
          rw [show u j * (cM w j * polyMeroHom w F * polyMeroHom w Aw) = cM w j *
              (polyMeroHom w Aw / polyMeroHom w Bw) * u j * polyMeroHom w F * polyMeroHom w Bw by
            field_simp [polyMeroHom_ne_zero w hBw], hs,
            div_mul_cancel₀ _ (polyMeroHom_ne_zero w (hFn hP)), mul_comm]
        exact ⟨_, _, hi j hj hP (a j), by
          change _ - polyMeroHom w (C (a j)) = _
          rw [huj, rat_deriv_poly_div, div_sub' (polyMeroHom_ne_zero w (pow_ne_zero 2 hB)),
            ← map_mul, ← map_sub]⟩
    obtain ⟨E, F, hP, hde⟩ := by simpa [show M - (M - 1) = 1 by omega] using hr (M - 1) (by omega)
    exact ⟨E, F, hP, (poly_div_eq_iff w (hFn hP) hBw).mp <| by
      rw [map_neg, neg_div, ← hde, map_mul, polyMeroHom_C, mul_div_assoc]; linear_combination ha1⟩
  rcases hdich with ⟨p, hkp⟩ | hdeg
  · obtain ⟨B₁, hBf, hB₁⟩ := rm_dvd hBw p
    have hBp : eval p Bw = 0 := by rw [hBf]; simp [zero_pow (by omega : Bw.rootMultiplicity p ≠ 0)]
    have hAp := coprime_eval_ne hcw hBp
    obtain ⟨E, F, ⟨hE, hFp⟩, hp⟩ := hgo (fun E F => E ≠ 0 ∧ eval p F ≠ 0) (by simp [haM])
      (fun h e => h.2 (by simp [e])) fun j {E F} hj ⟨hE, hFp⟩ α => by
        obtain ⟨E₀, hEf, hEp⟩ := rm_dvd hE p
        let s := E.rootMultiplicity p + Bw.rootMultiplicity p
        let A := E₀ * B₁; let B := C (j : ℂ) * F * Aw; let k := s - 1
        have hBp' : eval p B ≠ 0 := by simp [B, hj, hFp, hAp]
        refine ⟨fun h0 => ?_, by rw [eval_pow]; exact pow_ne_zero 2 hBp'⟩
        let N := C (s : ℂ) * A * B + (X - C p) * (derivative A * B - A * derivative B)
        rw [show nx j E F α = (X - C p) ^ k * N - B ^ 2 * C α by
          dsimp only [nx, N]; rw [show E * Bw = (X - C p) ^ s * A by
            rw [hEf, hBf]; dsimp [s, A]; rw [pow_add]; ring, show s = k + 1 by omega,
            derivative_mul, derivative_pow, derivative_X_sub_C, mul_one, Nat.add_sub_cancel,
            pow_succ (X - C p) k]; push_cast; ring] at h0
        rcases eq_or_ne α 0 with rfl | hα
        · have hN := (mul_eq_zero.mp (by simpa using h0)).resolve_left
            (pow_ne_zero k (X_sub_C_ne_zero p))
          simpa [N, show s ≠ 0 by omega, A, hEp, hB₁, hBp'] using congrArg (eval p) hN
        · simpa [zero_pow (by omega : k ≠ 0), hBp', hα] using congrArg (eval p) h0
    rcases eq_or_ne γ 0 with rfl | hγ; · simp [hE, hBw] at hp
    simpa [hBp, hγ, hAp, hFp] using congrArg (eval p) hp
  · obtain ⟨E, F, ⟨hE, hF, hEF⟩, hp⟩ := hgo (fun E F => E ≠ 0 ∧ F ≠ 0 ∧ E.natDegree ≤ F.natDegree)
      ⟨by simp [haM], one_ne_zero, by simp⟩ (·.2.1) fun j {E F} hj ⟨hE, hF, hEF⟩ α => by
        have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj
        let A := E * Bw; let B := C (j : ℂ) * F * Aw; have hA := mul_ne_zero hE hBw
        have hB := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hjc) hF) hAw
        have hlt : A.natDegree < B.natDegree := by
          rw [natDegree_mul hE hBw, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hjc) hF) hAw,
            natDegree_C_mul hjc]; omega
        let N := derivative A * B - A * derivative B
        have hN : N ≠ 0 := fun h0 => by
          obtain ⟨c, hc⟩ := (meroDeriv_eq_zero_iff w _).mp (by
            rw [rat_deriv_poly_div w A B, show derivative A * B - A * derivative B = 0 from h0,
              map_zero, zero_div])
          have e : A * 1 = C c * B := (poly_div_eq_iff w hB one_ne_zero).mp
            (by rw [polyMeroHom_C, ← hc, map_one, div_one])
          rw [mul_one] at e
          exact hlt.ne (by rw [e, natDegree_C_mul fun h => hA (e.trans (by simp [h]))])
        have hd1 {U V : ℂ[X]} (h : 1 ≤ U.natDegree + V.natDegree) :
            (derivative U * V).natDegree ≤ U.natDegree + V.natDegree - 1 :=
          if h0 : U.natDegree = 0 then by simp [derivative_eq_zero.mpr h0]
          else natDegree_mul_le.trans (have := natDegree_derivative_lt h0; by omega)
        have hNl : N.natDegree < (B ^ 2).natDegree := ((natDegree_sub_le _ _).trans (max_le
          (hd1 (by omega)) (mul_comm A _ ▸ add_comm A.natDegree _ ▸ hd1 (by omega)))).trans_lt
          (by rw [natDegree_pow]; omega)
        refine ⟨fun h => ?_, pow_ne_zero 2 hB, (natDegree_sub_le _ _).trans
          (max_le hNl.le (mul_comm (B ^ 2) _ ▸ natDegree_C_mul_le _ _))⟩
        rcases eq_or_ne α 0 with rfl | hα
        · exact hN (by simpa only [nx, C_0, mul_zero, sub_zero] using h)
        exact hNl.ne ((congrArg natDegree (eq_of_sub_eq_zero h)).trans
          (by rw [mul_comm, natDegree_C_mul hα]))
    rcases eq_or_ne γ 0 with rfl | hγ; · simp [hE, hBw] at hp
    have hd := congrArg natDegree hp; rw [natDegree_mul (neg_ne_zero.mpr hE) hBw, natDegree_neg,
      natDegree_mul (mul_ne_zero (C_ne_zero.mpr hγ) hAw) hF, natDegree_C_mul hγ] at hd; omega
private noncomputable def homPoly (P A B : ℂ[X]) (D : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff k) * A ^ k * B ^ (D - k)
private lemma homPoly_eval (P A B : ℂ[X]) {D : ℕ} (hD : P.natDegree ≤ D) {z : ℂ}
    (hB : eval z B ≠ 0) :
    eval z (homPoly P A B D) = eval z B ^ D * eval (eval z A / eval z B) P := by
  conv_rhs => arg 2; rw [as_sum_range_C_mul_X_pow P]
  simp only [homPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum, div_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [show eval z B ^ D = eval z B ^ k * eval z B ^ (D - k) by
    rw [← pow_add]; congr 1; have := Finset.mem_range.mp hk; omega]; field_simp [pow_ne_zero k hB]
private lemma rat_comp_dichotomy {P Q A₀ B₀ Aw Bw : ℂ[X]} (hcop : IsCoprime P Q)
    (hQd : 1 ≤ Q.natDegree) (hQ0 : eval (0 : ℂ) Q ≠ 0) (hcop0 : IsCoprime A₀ B₀)
    (hB₀0 : eval (0 : ℂ) B₀ ≠ 0) (hA₀0 : eval (0 : ℂ) A₀ = 0) (hA₀ : A₀ ≠ 0) (hBw : Bw ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (hweq : Aw * homPoly Q A₀ B₀ (max P.natDegree Q.natDegree) =
      C c * homPoly P A₀ B₀ (max P.natDegree Q.natDegree) * Bw)
    (hge2 : ∀ q ∈ Q.roots.toFinset, 2 ≤ Q.rootMultiplicity q) :
    (∃ p : ℂ, 2 ≤ Bw.rootMultiplicity p) ∨ Bw.natDegree < Aw.natDegree := by
  have hQ : Q ≠ 0 := fun h => by simp [h] at hQd
  have hB₀ : B₀ ≠ 0 := fun h => hB₀0 (by simp [h])
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_root Q (natDegree_pos_iff_degree_pos.mp hQd).ne'
  have hq0 : q ≠ 0 := fun e => hQ0 (e ▸ IsRoot.def.mp hq); set M := Q.rootMultiplicity q
  have hM2 := hge2 q ((mem_rfs hQ).mpr hq); have hPq := coprime_eval_ne hcop hq
  obtain ⟨Q₁, hQf, hQ₁⟩ := rm_dvd hQ q; set D := max P.natDegree Q.natDegree
  let H := A₀ - C q * B₀; have hH0 : H ≠ 0 := fun h =>
    by simpa [H, hA₀0, hq0, hB₀0] using congrArg (eval 0) h
  have hQs : Q.natDegree = M + Q₁.natDegree := by
    rw [hQf, natDegree_mul (pow_ne_zero M (X_sub_C_ne_zero q))
      fun h => hQ (by rw [hQf, h, mul_zero]), natDegree_pow, natDegree_X_sub_C, mul_one]
  have hMD : M ≤ D := le_trans (by omega) (le_max_right _ _)
  have hhQ : homPoly Q A₀ B₀ D = H ^ M * homPoly Q₁ A₀ B₀ (D - M) :=
    poly_eq_of_ae B₀.roots.toFinset fun z hz => by
      have b := mt (mem_rfs hB₀).mpr hz
      rw [eval_mul, eval_pow, homPoly_eval Q A₀ B₀ (le_max_right _ _) b,
        homPoly_eval Q₁ A₀ B₀ (by omega) b, show eval z H = eval z B₀ * (eval z A₀ / eval z B₀ - q)
          by simp [H]; field_simp [b], mul_pow,
        show eval z B₀ ^ D = eval z B₀ ^ M * eval z B₀ ^ (D - M) by
          rw [← pow_add, Nat.add_sub_of_le hMD]]
      conv_lhs => arg 2; rw [hQf]; simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      ring
  by_cases hHd : 1 ≤ H.natDegree
  · obtain ⟨p, hp⟩ := IsAlgClosed.exists_root H (natDegree_pos_iff_degree_pos.mp hHd).ne'
    have hpB : eval p B₀ ≠ 0 := fun h => coprime_eval_ne hcop0 h (by simpa [H, h] using hp)
    have hPh : eval p (homPoly P A₀ B₀ D) ≠ 0 := by
      rw [homPoly_eval P A₀ B₀ (le_max_left _ _) hpB, show eval p A₀ / eval p B₀ = q by
        rw [div_eq_iff hpB, ← sub_eq_zero]; simpa [H] using hp]
      exact mul_ne_zero (pow_ne_zero D hpB) hPq
    exact Or.inl ⟨p, hM2.trans <| (le_rootMultiplicity_iff hBw).mpr <|
      ((show IsCoprime ((X - C p) ^ M) (C c * homPoly P A₀ B₀ D) from
        ((irreducible_X_sub_C p).coprime_iff_not_dvd.mpr fun d => hPh <| by
          simpa [IsRoot, hc] using dvd_iff_isRoot.mp d).pow_left).dvd_of_dvd_mul_left <| by
            rw [← hweq, hhQ]; exact ((pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hp) M).mul_right _
              ).mul_left _)⟩
  · have hC := eq_C_of_natDegree_eq_zero (by omega : H.natDegree = 0)
    have hα : H.coeff 0 ≠ 0 := fun h => hH0 (by rw [hC, h, C_0])
    have hAe : A₀ = C q * B₀ + C (H.coeff 0) := by rw [eq_add_of_sub_eq hC, add_comm]
    set d := B₀.natDegree; have hBd : 1 ≤ d := by_contra fun _ => hA₀ <| by
      rw [hAe, eq_C_of_natDegree_eq_zero (by omega : d = 0), ← C_mul, ← C_add] at hA₀0 ⊢
      rw [eval_C.symm.trans hA₀0, C_0]
    have hAd : A₀.natDegree = d := by rw [hAe, natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_C_mul hq0, natDegree_C]; omega), natDegree_C_mul hq0]
    have hAl : A₀.leadingCoeff = q * B₀.leadingCoeff := by
      rw [leadingCoeff, hAd, hAe, coeff_add, coeff_C_mul, coeff_C_of_ne_zero (by omega), add_zero]
      rfl
    have hdh {R : ℂ[X]} {K : ℕ} (hRK : R.natDegree ≤ K) (hRq : eval q R ≠ 0) :
        homPoly R A₀ B₀ K ≠ 0 ∧ (homPoly R A₀ B₀ K).natDegree = K * d := by
      have hnz : (homPoly R A₀ B₀ K).coeff (K * d) ≠ 0 := by
        rw [show (homPoly R A₀ B₀ K).coeff (K * d) = B₀.leadingCoeff ^ K * eval q R by
          conv_rhs => arg 2; rw [as_sum_range_C_mul_X_pow R]
          simp only [homPoly, finsetSum_coeff, mul_assoc, coeff_C_mul, eval_finsetSum, eval_mul,
            eval_C, eval_pow, eval_X, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hle : k ≤ K := by have := Finset.mem_range.mp hk; omega
          have he : K = k + (K - k) := (Nat.add_sub_of_le hle).symm
          rw [show K * d = k * d + (K - k) * d by rw [← Nat.add_mul, ← he],
            coeff_mul_top (by rw [natDegree_pow, hAd]) (natDegree_pow _ _).le,
            show (A₀ ^ k).coeff (k * d) = _ by rw [← hAd, ← natDegree_pow, ← leadingCoeff,
              leadingCoeff_pow, hAl, mul_pow], ← natDegree_pow, ← leadingCoeff, leadingCoeff_pow]
          (conv_rhs => arg 1; rw [he, pow_add]); ring]
        exact mul_ne_zero (pow_ne_zero K (leadingCoeff_ne_zero.mpr hB₀)) hRq
      exact ⟨fun h => hnz (by simp [h]), le_antisymm ((natDegree_sum_le _ _).trans (Finset.sup_le
        fun k hk => natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans (by
          rw [natDegree_C, zero_add, natDegree_pow, hAd, natDegree_pow, ← Nat.add_mul,
            Nat.add_sub_of_le (by have := Finset.mem_range.mp hk; omega)]))))
        (le_natDegree_of_ne_zero hnz)⟩
    obtain ⟨hP0, hPd⟩ := hdh (le_max_left _ _) hPq; have hαM := pow_ne_zero M hα
    obtain ⟨hQ1, hQd'⟩ := hdh (by omega : Q₁.natDegree ≤ D - M) hQ₁
    have hd := congrArg natDegree hweq
    rw [natDegree_mul (fun h => hP0 (by simpa [h, C_eq_zero, hc, hBw] using hweq.symm))
        (by rw [hhQ, hC, ← map_pow]; exact mul_ne_zero (C_ne_zero.mpr hαM) hQ1), hhQ, hC, ← map_pow,
      natDegree_C_mul hαM, hQd', natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) hP0) hBw,
      natDegree_C_mul hc, hPd, show max P.natDegree Q.natDegree = D from rfl] at hd
    exact Or.inr (have := Nat.mul_lt_mul_of_pos_right (by omega : D - M < D) hBd; by omega)
private lemma adjLog_poles {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} (hD : IsFieldDeriv D)
    (cF : ℂ →+* Ω) (hcstF : ∀ x, D x = 0 ↔ ∃ c, x = cF c) {K₀ K L : Subfield Ω}
    (hc0 : ∀ c, cF c ∈ K₀) (h0K : K₀ ≤ K) (hKD : IsDiffSubfield D K) {θ d b g y : Ω} (hd : d ∈ K)
    (hθ : D θ = d) (hno : ¬ ∃ u ∈ K, D u = d) (hb : b ∈ K) {cp : ℂ} (hcp : cp ≠ 0) (P : ℂ[X])
    (S : Finset ℂ) (m : ℂ → ℕ) (cf : ℂ → ℕ → ℂ) {q : ℂ} (hq : q ∈ S) (hM : 1 ≤ m q)
    (hL : IsElemTower D K₀ L) (hy : y ∈ L) (hdy : D y = g)
    (hge : g = eval₂ cF (cF cp * (θ + b)) P + ∑ r ∈ S, ∑ j ∈ Finset.Icc 1 (m r),
      cF (cf r j) / (cF cp * (θ + b) - cF r) ^ j) :
    ∃ (γ : ℂ) (u : ℕ → Ω), u (m q) = 0 ∧ cF (cf q 1 * cp⁻¹ ^ 1) = D (u 1) + cF γ * (d + D b) ∧
      ∀ j ∈ Finset.Icc 1 (m q - 1),
        cF (cf q (j + 1) * cp⁻¹ ^ (j + 1)) = D (u (j + 1)) - (j : Ω) * (d + D b) * u j := by
  classical
  have hK0 : ∀ x, D x = 0 → x ∈ K₀ := fun _ hx => let ⟨c, e⟩ := (hcstF _).mp hx; e ▸ hc0 c
  let cK : ℂ →+* K := cF.codRestrict K.toSubring fun α => h0K (hc0 α)
  let bq (r) : K := ⟨b, hb⟩ - cK (cp⁻¹ * r); let aK (r) (j) : K := cK (cf r j * cp⁻¹ ^ j)
  let f := algebraMap K[X] (FractionRing K[X])
  have hPi : Irreducible (X + C (bq q)) :=
    by simpa [sub_neg_eq_add] using irreducible_X_sub_C (-bq q)
  let gr := f ((P.map cK).comp (C (cK cp) * (X + C ⟨b, hb⟩))) +
    ∑ r ∈ S.erase q, ∑ j ∈ Finset.Icc 1 (m r), f (C (aK r j)) / f (X + C (bq r)) ^ j
  have hreg : IsLocalAt (X + C (bq q)) gr := isLocalAt_add hPi (isLocalAt_poly hPi _) <|
    isLocalAt_sum hPi _ _ fun r hr => isLocalAt_sum hPi _ _ fun j _ =>
      ⟨C (aK r j), (X + C (bq r)) ^ j, fun ⟨_, hu⟩ => Finset.ne_of_mem_erase hr <|
        mul_left_cancel₀ (inv_ne_zero hcp) <| cK.injective <| by
          have he := eq_zero_of_pow_eq_zero (show (-bq q + bq r) ^ j = 0 by
            simpa using congrArg (eval (-bq q)) hu)
          simp only [bq] at he; linear_combination -he, by dsimp [f]; rw [map_pow]⟩
  obtain ⟨e, heP, heD, hcst⟩ := adjLog_equiv hD (fun _ => (h0K <| hK0 _ ·)) hKD hd hθ hno
  let x := (∑ j ∈ Finset.Icc 1 (m q), f (C (aK q j)) / f (X + C (bq q)) ^ j) + gr
  have hex : (e x).1 = g := by
    have hs (r j) : cF (cf r j) / (cF cp * (θ + b) - cF r) ^ j = (aK r j).1 / (θ + (bq r).1) ^ j :=
      by rw [show cF cp * (θ + b) - cF r = cF cp * (θ + (bq r).1) by
           simp only [bq, cK, Subfield.coe_sub, RingHom.codRestrict_apply, mul_add, mul_sub,
             ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcp, one_mul]; ring]
         change _ = cF _ / _
         simp only [mul_pow, map_mul, map_pow, map_inv₀, div_eq_mul_inv, mul_inv]; ring
    simp only [x, gr, f, map_add, map_sum, map_div₀, map_pow, Subfield.coe_add,
      AddSubmonoidClass.coe_finsetSum, Subfield.coe_div, SubmonoidClass.coe_pow, heP, eval₂_comp,
      eval₂_map, eval₂_mul, eval₂_add, eval₂_X, eval₂_C, Subfield.coe_subtype, hge]
    rw [show K.subtype.comp cK = cF from rfl, show (cK cp : Ω) = cF cp from rfl,
      ← Finset.add_sum_erase S _ hq]; simp_rw [hs]; ring
  obtain ⟨γK, u, hγ0, _, huM, ha1, haj⟩ := log_trans_linear_pole_relations (hD.restrict hKD) ⟨d, hd⟩
    (bq q) hcst hM (aK q) hreg (hasLiouvilleForm_of_equiv e (fun z => Subtype.ext (heD z))
      (hasLiouvilleForm_of_elem_primitive hD hK0 (h0K.trans le_adj) (adjLog_isDiff hD hKD hd hθ) hL
        (e x).2 hy (hdy.trans hex.symm)))
  obtain ⟨γ, hγ⟩ := (hcstF γK.1).mp (congrArg Subtype.val hγ0)
  have hDb : D (bq q).1 = D b :=
    (hD.map_sub b (cF _)).trans (by rw [(hcstF _).mpr ⟨_, rfl⟩, sub_zero])
  exact ⟨γ, fun j => (u j).1, congrArg Subtype.val huM, by
      have := congrArg Subtype.val ha1
      simp only [Subfield.coe_add, Subfield.coe_mul, hγ, hDb] at this; exact this,
    fun j hj => by have := congrArg Subtype.val (haj j hj); push_cast at this; rwa [hDb] at this⟩
private lemma rat_log_step_barrier {P Q : ℂ[X]} (hcop : IsCoprime P Q) (hQd : 1 ≤ Q.natDegree)
    (hQ0 : eval (0 : ℂ) Q ≠ 0) {g₀ g H : ℂ → ℂ} (hg₀r : toMero 0 g₀ ∈ ratSubfield 0)
    (hg₀a : AnalyticAt ℂ g₀ 0) (hg₀0 : g₀ 0 = 0) (hg0 : g 0 = 0)
    (hgd : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (eval (g₀ z) P / eval (g₀ z) Q) z)
    (hgnr : toMero 0 g ∉ ratSubfield 0)
    (hHd : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt H (eval (g z) P / eval (g z) Q) z) :
    IsElementaryAt g 0 ∧ ¬ IsLiouvilleElementary H := by
  classical
  have hQ : Q ≠ 0 := fun h => hQ0 (by simp [h])
  obtain ⟨A₀, B₀, hcop0, hB₀0, hg₀e⟩ := rat_germ_eval_eq hg₀a hg₀r
  have hA₀0 := (div_eq_zero_iff.mp (hg₀e.self_of_nhds.symm.trans hg₀0)).resolve_right hB₀0
  let D := max P.natDegree Q.natDegree; let Ph := homPoly P A₀ B₀ D; let Qh := homPoly Q A₀ B₀ D
  have hQh0 : eval (0 : ℂ) Qh ≠ 0 := by
    rw [homPoly_eval Q A₀ B₀ (le_max_right _ _) hB₀0]; simp [hA₀0, hB₀0, hQ0]
  have hQh : Qh ≠ 0 := fun h => hQh0 (by simp [h])
  have hfg : (fun z => eval (g₀ z) P / eval (g₀ z) Q) =ᶠ[𝓝 0] fun z => eval z Ph / eval z Qh := by
    filter_upwards [hg₀e, poly_ev_ne hB₀0] with z e b
    rw [e, homPoly_eval P A₀ B₀ (le_max_left _ _) b, homPoly_eval Q A₀ B₀ (le_max_right _ _) b,
      mul_div_mul_left _ _ (pow_ne_zero D b)]
  obtain ⟨Ar, Br, cr, hBr0, _, hAr0, hhdr, hrif⟩ := rat_integral_decomp Ph Qh hQh0
  let S := Qh.roots.toFinset.filter (cr · ≠ 0)
  have h0S : (0 : ℂ) ∉ S := fun h => hQh0 ((mem_rfs hQh).mp (Finset.mem_filter.mp h).1)
  have hge : g =ᶠ[𝓝 0] fun x => eval x Ar / eval x Br + ∑ p ∈ S, cr p * log (1 - x / p) :=
    (eventuallyEq_of_hasDerivAt_eq (by simp [hg0, hAr0]) hgd
      (by filter_upwards [hhdr, hfg] with _ a e; exact e ▸ a)).trans <| Eventually.of_forall
      fun _ => congrArg _ (Finset.sum_subset (Finset.filter_subset _ _) fun p h n =>
        by simp [show cr p = 0 by simpa [S, h] using n]).symm
  have hgel := (((IsElementaryAt.poly Ar 0).div (IsElementaryAt.poly Br 0) hBr0).add
    (IsElementaryAt.finset_sum S _ 0 fun _ _ => (IsElementaryAt.const _ 0).mul
      IsElementaryAt.log_one_sub_div)).congr hge.symm
  obtain ⟨p₀, hp₀⟩ : S.Nonempty := by_contra fun he => hgnr <| by
    rw [toMero_congr (hge.mono fun _ h => by
      simpa [Finset.not_nonempty_iff_eq_empty.mp he] using h), toMero_rat Ar Br hBr0]
    exact rat_div_mem 0 Ar Br
  refine ⟨hgel, fun hLE => ?_⟩
  have hBr : Br ≠ 0 := fun h => hBr0 (by simp [h]); let F := S ∪ Br.roots.toFinset
  have h0F : (0 : ℂ) ∉ F := by simp [F, h0S, mem_rfs hBr, hBr0]
  have hnB {z} : z ∉ F → eval z Br ≠ 0 := mt (Finset.mem_union_right _ ∘ (mem_rfs hBr).mpr)
  obtain ⟨h, hheq, U, hUo, hUc, h0U, hhan, w, hwU, hwF, _, L, hLtow, hhL⟩ :=
    isLiouvilleElementary_avoid_finset hLE F
  let yf (z : ℂ) (v : ℂ → ℂ) := eval z Ar / eval z Br + ∑ p ∈ S, cr p * v p
  let Φ (z : ℂ) (v : ℂ → ℂ) := deriv h z * eval (yf z v) Q - eval (yf z v) P
  have hwS : w ∉ S := mt (Finset.mem_union_left _) hwF
  obtain ⟨l, hl, hrel⟩ := analytic_continue_log_rel (hUo.sdiff F.finite_toSet.isClosed)
    (isPreconnected_sdiff_finset hUo hUc F) ⟨h0U, h0F⟩ S h0S Φ
    (fun z u v hv => by simp only [Φ, show yf z u = yf z v from
      congrArg (_ + ·) (Finset.sum_congr rfl fun p h => by rw [hv p h])])
    (fun l hV ha z hz =>
      have hy := ((poly_analyticAt Ar z).div (poly_analyticAt Br z) (hnB (hV hz).1.2)).fun_add
        (analyticAt_fsum S fun p h => analyticAt_const.fun_mul (ha p h z hz))
      ((hhan z (hV hz).1.1).deriv.fun_mul ((poly_analyticAt Q _).comp hy)).fun_sub
        ((poly_analyticAt P _).comp hy))
    (by filter_upwards [hheq.deriv, hHd, hge, (Q.continuous.continuousAt.comp
          hgel.analyticAt.continuousAt).eventually_ne (by simpa [hg0] using hQ0)]
          with z a b e (q : eval (g z) Q ≠ 0)
        simp only [Φ, yf, ← e, a, b.deriv, div_mul_cancel₀ _ q, sub_self])
    ⟨hwU, hwF⟩ hwS
  have hcp := (Finset.mem_filter.mp hp₀).2; let S' := S.erase p₀
  have hD := meroDeriv_isFieldDeriv w; let K := logSubfield w S' l
  obtain ⟨hKD, hno'⟩ := iter_log_no_deriv w S' (hwS ∘ Finset.mem_of_mem_erase) l
    fun _ h => hl _ (Finset.mem_of_mem_erase h)
  have h0K : ratSubfield w ≤ K := fun _ h => Subfield.subset_closure (Or.inl h)
  let θ := toMero w (l p₀); let dp := toMero w (fun _ => (1 : ℂ)) / toMero w (· - p₀)
  have hdp := h0K (res_mem_rat w 1 p₀)
  have hθ := meroDeriv_log_at (fun e : w = p₀ => hwS (e ▸ hp₀)) (hl p₀ hp₀).1 (hl p₀ hp₀).2
  have hno : ¬ ∃ y ∈ K, meroDeriv w y = dp := fun h =>
    one_ne_zero (hno' {p₀} 1 (by simp [S']) (by simpa [dp] using h) p₀ (by simp))
  let rM := polyMeroHom w Ar / polyMeroHom w Br; let ψ (z : ℂ) := yf z (l · z)
  obtain ⟨hLa₂, hLd₂⟩ := meroDeriv_log_sum w S hwS cr l hl
  have haA₂ := (poly_analyticAt Ar w).fun_div (poly_analyticAt Br w) (hnB hwF)
  have hψa : AnalyticAt ℂ ψ w := haA₂.fun_add hLa₂
  have hci : cM w (cr p₀) * cM w (cr p₀)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hcp, map_one]
  let b := cM w (cr p₀)⁻¹ * (rM + ∑ p ∈ S', cM w (cr p) * toMero w (l p))
  have hb : b ∈ K := K.mul_mem (h0K (cM_mem w _)) <| K.add_mem (h0K (rat_div_mem w Ar Br)) <|
    K.sum_mem fun p h => K.mul_mem (h0K (cM_mem w _)) (Subfield.subset_closure (Or.inr ⟨p, h, rfl⟩))
  have hψe : toMero w ψ = cM w (cr p₀) * (θ + b) := by
    rw [toMero_add haA₂ hLa₂, toMero_rat Ar Br (hnB hwF), toMero_sum w S _ fun p h =>
        analyticAt_const.fun_mul (hl p h).1, Finset.sum_congr rfl fun p h => by
        rw [toMero_mul analyticAt_const (hl p h).1, ← cM_apply], ← Finset.add_sum_erase S _ hp₀]
    change rM + (cM w (cr p₀) * θ + _) = _
    linear_combination -(rM + ∑ p ∈ S', cM w (cr p) * toMero w (l p)) * hci
  have hDb : dp + meroDeriv w b = cM w (cr p₀)⁻¹ *
      (meroDeriv w rM + ∑ p ∈ S, toMero w (fun _ => cr p) / toMero w (· - p)) := by
    have h1 := congrArg (cM w (cr p₀)⁻¹ * meroDeriv w ·) hψe
    rw [hD.2, meroDeriv_cM, zero_mul, zero_add, hD.1, hθ, ← mul_assoc, mul_comm _ (cM w _), hci,
      one_mul, toMero_add haA₂ hLa₂, hD.1, hLd₂, toMero_rat Ar Br (hnB hwF)] at h1; exact h1.symm
  have hwe : dp + meroDeriv w b = cM w (cr p₀)⁻¹ * (polyMeroHom w Ph / polyMeroHom w Qh) := by
    let Pr : ℂ[X] := ∏ p ∈ S, (X - C p); have hPr := Finset.prod_ne_zero_iff.mpr
      fun p (_ : p ∈ S) => X_sub_C_ne_zero p; have hBP := mul_ne_zero (pow_ne_zero 2 hBr) hPr
    have hdm (z) : meroDeriv z (polyMeroHom z Ar / polyMeroHom z Br) + ∑ p ∈ S,
        toMero z (fun _ => cr p) / toMero z (· - p) = polyMeroHom z ((derivative Ar * Br -
        Ar * derivative Br) * Pr + Br ^ 2 * ∑ p ∈ S, C (cr p) * ∏ q ∈ S.erase p, (X - C q)) /
        polyMeroHom z (Br ^ 2 * Pr) := by
      rw [rat_deriv_poly_div, sum_res_eq_div, div_add_div _ _
        (polyMeroHom_ne_zero z (pow_ne_zero 2 hBr)) (polyMeroHom_ne_zero z hPr)]; simp [Pr]
    obtain ⟨hLa, hLd⟩ := deriv_log_sum_zero h0S cr
    rw [hDb, hdm w, (poly_div_eq_iff w hBP hQh).mpr <| (poly_div_eq_iff 0 hBP hQh).mp <| by
      rw [← hdm 0, ← toMero_rat Ar Br hBr0, ← hLd, ← (meroDeriv_isFieldDeriv 0).1,
        ← toMero_add ((poly_analyticAt Ar 0).fun_div (poly_analyticAt Br 0) hBr0) hLa,
        ← toMero_congr hge, meroDeriv_toMero_of_hasDerivAt hgel.analyticAt
          (by filter_upwards [hgd, hfg] with _ a e; exact e ▸ a), toMero_rat Ph Qh hQh0]]
  let evH := eval₂RingHom (cM w) (toMero w ψ)
  have hQψ : evH Q ≠ 0 := fun h0 => by
    let cK : ℂ →+* K := (cM w).codRestrict K.toSubring fun α => h0K (cM_mem w α)
    have hd := congrArg natDegree <| log_transcendental_of_no_deriv hD hKD hdp hθ hno
      ((Q.map cK).comp (C (cK (cr p₀)) * (X + C ⟨b, hb⟩)))
      (by rw [eval₂_comp, eval₂_map, ← h0]; simp [evH, hψe]; rfl)
    rw [natDegree_comp, natDegree_map, natDegree_C_mul ((map_ne_zero_iff cK cK.injective).mpr hcp),
      natDegree_X_add_C, mul_one, natDegree_zero] at hd; omega
  have hdh : meroDeriv w (toMero w h) = evH P / evH Q := by
    have hpa (R) : AnalyticAt ℂ (fun z => eval (ψ z) R) w := (poly_analyticAt R _).comp hψa
    have hqe (R) : evH R = toMero w fun z => eval (ψ z) R := Polynomial.induction_on' R
      (fun A B a b => by simp [map_add, a, b, ← toMero_add (hpa A) (hpa B), eval_add]) fun n α => by
        simp [← C_mul_X_pow_eq_monomial, evH, cM_apply, ← toMero_pow hψa,
          ← toMero_mul analyticAt_const (hψa.fun_pow n)]
    have hha := (hhan w hwU).deriv
    rw [eq_div_iff hQψ, meroDeriv_toMero (hhan w hwU), hqe P, hqe Q, ← toMero_mul hha (hpa Q),
      ← sub_eq_zero, ← toMero_sub (hha.fun_mul (hpa Q)) (hpa P),
      toMero_eq_zero_iff ((hha.fun_mul (hpa Q)).fun_sub (hpa P))]; exact hrel
  obtain ⟨P₀, cf, hpf, hcfp⟩ := pf_poly P Q hQ; let SQ := Q.roots.toFinset
  obtain ⟨q, hq, hcase⟩ : ∃ q ∈ SQ, Q.rootMultiplicity q = 1 ∨ ∀ r ∈ SQ, 2 ≤ Q.rootMultiplicity r :=
    if h1 : ∃ q ∈ SQ, Q.rootMultiplicity q = 1 then let ⟨q, h, e⟩ := h1; ⟨q, h, Or.inl e⟩
    else let ⟨q, h⟩ := IsAlgClosed.exists_root Q (natDegree_pos_iff_degree_pos.mp hQd).ne'
      ⟨q, (mem_rfs hQ).mpr h, Or.inr fun r hr => by_contra fun _ => h1 ⟨r, hr,
        have := (rootMultiplicity_pos hQ).mpr ((mem_rfs hQ).mp hr); by omega⟩⟩
  obtain ⟨γ, u, huM, ha1, haj⟩ := adjLog_poles hD (cM w)
    (fun x => by simp_rw [cM_apply]; exact meroDeriv_eq_zero_iff w x) (cM_mem w) h0K hKD hdp hθ hno
    hb hcp P₀ SQ Q.rootMultiplicity cf hq ((rootMultiplicity_pos hQ).mpr ((mem_rfs hQ).mp hq))
    hLtow hhL hdh ((hpf evH hQψ).trans (by simp [evH, hψe]; rfl))
  have haM := mul_ne_zero ((hcfp q hq).1 hcop) (pow_ne_zero (Q.rootMultiplicity q)
    (inv_ne_zero hcp))
  have hlin (z α) : meroDeriv z (toMero z fun x => eval x (C α * X)) = cM z α := by
    rw [meroDeriv_poly, derivative_C_mul, derivative_X, mul_one]; rfl
  rcases hcase with hM1 | hge2
  · rw [show u 1 = 0 from hM1 ▸ huM, hD.map_zero, zero_add] at ha1
    rcases eq_or_ne γ 0 with rfl | hγ; · exact (hM1 ▸ haM) ((cM w).injective (by simpa using ha1))
    refine rat_no_deriv_of_nonzero_res w S cr hp₀ hcp ⟨_, (ratSubfield w).sub_mem
      (poly_mem_ratSubfield w (C (γ⁻¹ * cf q 1) * X)) (rat_div_mem w Ar Br), ?_⟩
    rw [hD.map_sub, hlin, show cM w (γ⁻¹ * cf q 1) = cM w (cr p₀) * (dp + meroDeriv w b) by
      simpa only [pow_one, ← mul_assoc, ← map_mul, inv_mul_cancel_right₀ hcp, inv_mul_cancel₀ hγ,
        map_one, one_mul, mul_right_comm _ (cr p₀), mul_right_comm _ _ γ] using
        congrArg (cM w (γ⁻¹ * cr p₀) * ·) ha1, hDb, ← mul_assoc, hci, one_mul, add_sub_cancel_left]
  · obtain ⟨Aw, Bw, hBw, hcw, hAB⟩ := rat_coprime_repr w
      (hwe ▸ (ratSubfield w).mul_mem (cM_mem w _) (rat_div_mem w Ph Qh))
    have hweq : Aw * Qh = C (cr p₀)⁻¹ * Ph * Bw :=
      (poly_div_eq_iff w hBw hQh).mp (by rw [← hAB, hwe, map_mul, mul_div_assoc]; rfl)
    have hpr := (Finset.mem_filter.mp hp₀).1
    have hA₀ : A₀ ≠ 0 := fun h0 => hcp <| hrif.mp ⟨_, poly_mem_ratSubfield 0
      (C (eval 0 P / eval 0 Q) * X), by
        rw [hlin, cM_apply, ← toMero_div (poly_analyticAt Ph 0) (poly_analyticAt Qh 0) hQh0]
        exact (toMero_congr (hfg.symm.trans <| hg₀e.mono fun _ (e : g₀ _ = _) =>
          by simp only [e, h0, eval_zero, zero_div])).symm⟩ p₀ hpr
    have hAw : Aw ≠ 0 := fun h0 => hcp <| hrif.mp ⟨0, (ratSubfield 0).zero_mem, by
      rw [show Ph = 0 from ((mul_eq_zero.mp (by rw [← hweq, h0, zero_mul])).resolve_right hBw |>
          mul_eq_zero.mp).resolve_left (C_ne_zero.mpr (inv_ne_zero hcp)),
        (meroDeriv_isFieldDeriv 0).map_zero,
        (toMero_congr (Eventually.of_forall fun _ => eval_zero)).trans (toMero_zero 0),
        zero_div]⟩ p₀ hpr
    rw [hAB, cM_apply w γ] at ha1
    exact rat_pole_obstruction w (hge2 q hq) (fun j => cf q j * (cr p₀)⁻¹ ^ j) haM γ hAw hBw hcw
      (rat_comp_dichotomy hcop hQd hQ0 hcop0 hB₀0 hA₀0 hA₀ hBw (inv_ne_zero hcp) hweq hge2)
      u huM ha1 fun j h => hAB ▸ haj j h

/-- Picard iterates of coprime `y' = P(y)/Q(y)` (`Q(0) ≠ 0`) are all elementary iff all rational. -/
theorem autonomous_rational_log_barrier (P Q : ℂ[X]) (hcop : IsCoprime P Q)
    (hQ0 : eval (0 : ℂ) Q ≠ 0) {φ : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq (fun p => eval p.2 P / eval p.2 Q) φ) :
    ((∀ k : ℕ, IsElementaryAt (φ k) 0) ↔ ∀ k : ℕ, toMero 0 (φ k) ∈ ratSubfield 0) ∧
    ((∀ k : ℕ, IsElementaryAnalytic (φ k)) ↔ ∀ k : ℕ, toMero 0 (φ k) ∈ ratSubfield 0) ∧
    ((∀ k : ℕ, IsLiouvilleElementary (φ k)) ↔ ∀ k : ℕ, toMero 0 (φ k) ∈ ratSubfield 0) ∧
    ((∀ k : ℕ, IsLiouvilleAt (φ k) 0) ↔ ∀ k : ℕ, toMero 0 (φ k) ∈ ratSubfield 0) ∧
    ((∃ k : ℕ, toMero 0 (φ k) ∉ ratSubfield 0) →
      ∃ k₀ : ℕ, 2 ≤ k₀ ∧ (∀ k < k₀, toMero 0 (φ k) ∈ ratSubfield 0) ∧
        toMero 0 (φ k₀) ∉ ratSubfield 0 ∧ (∀ k ≤ k₀, IsElementaryAt (φ k) 0) ∧
        ¬ IsLiouvilleElementary (φ (k₀ + 1)) ∧
        (∀ m : ℕ, k₀ + 1 ≤ m → ¬ IsLiouvilleAt (φ m) 0 ∧ ¬ IsElementaryAt (φ m) 0)) := by
  have hfan : AnalyticAt ℂ (fun p : ℂ × ℂ => eval p.2 P / eval p.2 Q) (0, 0) :=
    AnalyticAt.comp (g := fun y => eval y P / eval y Q) (f := Prod.snd)
      ((poly_analyticAt P 0).fun_div (poly_analyticAt Q 0) hQ0) analyticAt_snd
  have hre {k} (hr : toMero 0 (φ k) ∈ ratSubfield 0) : IsElementaryAt (φ k) 0 :=
    let ⟨A, B, _, hB0, he⟩ := rat_germ_eval_eq (picardSeq_analyticAt hfan hφ k).1 hr
    ((IsElementaryAt.poly A 0).div (IsElementaryAt.poly B 0) hB0).congr he.symm
  have hbar (hex : ∃ k, toMero 0 (φ k) ∉ ratSubfield 0) : ∃ k₀ ≥ 2,
      (∀ k < k₀, toMero 0 (φ k) ∈ ratSubfield 0) ∧ toMero 0 (φ k₀) ∉ ratSubfield 0 ∧
      (∀ k ≤ k₀, IsElementaryAt (φ k) 0) ∧ ¬ IsLiouvilleElementary (φ (k₀ + 1)) ∧
      ∀ m ≥ k₀ + 1, ¬ IsLiouvilleAt (φ m) 0 ∧ ¬ IsElementaryAt (φ m) 0 := by
    classical
    have hQd : 1 ≤ Q.natDegree := by_contra fun _ => by
      have hC := eq_C_of_natDegree_eq_zero (by omega : Q.natDegree = 0)
      have hp : ∀ k, ∃ R, φ k =ᶠ[𝓝 0] (eval · R) := Nat.rec ⟨0, hφ.1.trans (by simp)⟩
        fun k ⟨R, hk⟩ => ⟨intPoly ((C (Q.coeff 0)⁻¹ * P).comp R), eventuallyEq_of_hasDerivAt_eq
          ((hφ.2 k).1.trans (intPoly_eval_zero _).symm) (hφ.2 k).2 (hk.mono fun z hz =>
            ((intPoly _).hasDerivAt z).congr_deriv <| by
              dsimp only; conv_rhs => arg 2; rw [hC]
              simp [derivative_intPoly, eval_comp, hz, div_eq_inv_mul])⟩
      let ⟨k, hn⟩ := hex; let ⟨R, hk⟩ := hp k; exact hn (toMero_congr hk ▸ poly_mem_ratSubfield 0 R)
    let k₀ := Nat.find hex; have hks : toMero 0 (φ k₀) ∉ ratSubfield 0 := Nat.find_spec hex
    have hkm {k} (hk : k < k₀) : toMero 0 (φ k) ∈ ratSubfield 0 := not_not.mp (Nat.find_min hex hk)
    have hk2 : 2 ≤ k₀ := by_contra fun _ => hks <| by
      rcases (by omega : k₀ = 0 ∨ k₀ = 1) with h | h <;> rw [h]
      · exact toMero_congr hφ.1 ▸ const_mem_ratSubfield 0 0
      · exact toMero_congr (eventuallyEq_of_hasDerivAt_eq ((hφ.2 0).1.trans (by simp)) (hφ.2 0).2
          (hφ.1.mono fun z h => ((C (eval 0 P / eval 0 Q) * X).hasDerivAt z).congr_deriv
            (by simp [h]))) ▸ poly_mem_ratSubfield 0 _
    obtain ⟨hpa, hp0⟩ := picardSeq_analyticAt hfan hφ (k₀ - 1)
    obtain ⟨hkel, hnL⟩ := rat_log_step_barrier hcop hQd hQ0 (hkm (by omega)) hpa hp0
      (picardSeq_analyticAt hfan hφ k₀).2
      (by simpa [show k₀ - 1 + 1 = k₀ by omega] using (hφ.2 (k₀ - 1)).2) hks (hφ.2 k₀).2
    have hsm (R : ℂ[X]) (y) : (∑ i : Fin (R.natDegree + 1), R.coeff i * y ^ (i : ℕ)) = eval y R :=
      by rw [Fin.sum_univ_eq_sum_range fun k => R.coeff k * y ^ k]
         conv_rhs => rw [as_sum_range_C_mul_X_pow R]; simp [eval_finsetSum]
    exact ⟨k₀, hk2, fun _ => hkm, hks, fun _ h => h.eq_or_lt.elim (· ▸ hkel) (hre ∘ hkm), hnL,
      picard_nonelementary_irreversible (a := fun i _ => P.coeff i) (b := fun j _ => Q.coeff j)
        hfan (fun _ => isLiouvilleAt_const _ 0) (fun _ => isLiouvilleAt_const _ 0) (by rwa [hsm])
        (((Q.continuous.continuousAt.comp (f := Prod.snd) (x := (0, 0))
          continuousAt_snd).eventually_ne hQ0).mono fun p (hp : eval p.2 Q ≠ 0) =>
            by rw [hsm, hsm, div_mul_cancel₀ _ hp]) hφ (hnL ∘ isLiouvilleAt_isLiouvilleElementary)⟩
  obtain ⟨e1, e2, e3, e4⟩ := elem_tfae (fun hr k => hre (hr k)) fun h k =>
    by_contra fun hnr => let ⟨k₀, _, _, _, _, hn, _⟩ := hbar ⟨k, hnr⟩; hn (h (k₀ + 1))
  exact ⟨e1, e2, e3, e4, hbar⟩
private noncomputable def gBin (α : ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∏ i ∈ Finset.range k, (α - i)
open Finset in
private lemma gBinVand (α : ℝ) : ∀ q k : ℕ,
    (∑ j ∈ range (k + 1), (q.choose j : ℝ) * gBin α (k - j)) = gBin (α + q) k
  | 0, k => by
    rw [sum_eq_single 0 (fun j _ h => by cases j <;> simp_all) (by simp)]; simp
  | q + 1, 0 => by simp [gBin]
  | q + 1, k + 1 => by
    have ih0 := gBinVand α q k; have ih1 := gBinVand α q (k + 1)
    rw [sum_range_succ' _ (k + 1), Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero] at ih1 ⊢
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
      Nat.succ_sub_succ_eq_sub] at ih1 ⊢
    rw [show (∑ x ∈ range (k + 1), (q.choose x : ℝ) * gBin α (k - x) +
      ∑ x ∈ range (k + 1), (q.choose (x + 1) : ℝ) * gBin α (k - x)) + gBin α (k + 1) =
      gBin (α + q) (k + 1) + gBin (α + q) k by linear_combination ih0 + ih1]
    set β := α + (q : ℝ)
    simp only [gBin]
    rw [Nat.cast_one, show α + ((q : ℝ) + 1) = β + 1 by dsimp [β]; ring,
      show (∏ i ∈ range (k + 1), (β + 1 - i)) = (β + 1) * ∏ i ∈ range k, (β - i) by
        rw [prod_range_succ' _ k, Nat.cast_zero, sub_zero, mul_comm]
        exact congrArg _ (prod_congr rfl fun _ _ => by push_cast; ring),
      prod_range_succ _ k, Nat.factorial_succ k]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity, hkf]; push_cast; ring
open Finset in
private lemma cycDecomp {r m q : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) (hq : q = m - 1 ∨ q = m) :
    ∃ (A : ℂ[X]) (c : ℝ), 0 < c ∧ ∀ x : ℂ, x ^ r ≠ 1 →
      HasDerivAt (fun z => z * eval (z ^ r - 1) A / (z ^ r - 1) ^ (m - 1) +
        if q = m then z else 0) (x ^ (q * r) / (x ^ r - 1) ^ m - c * (r / (x ^ r - 1))) x := by
  have hrr : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let β : ℕ → ℝ := Nat.rec (-(q.choose 0 : ℝ) / (r * (m - 1 : ℕ))) fun j bj =>
    ((q.choose (j + 1) : ℝ) - (1 - r * (m - (j + 1) : ℕ)) * bj) / -(r * (m - 1 - (j + 1) : ℕ))
  have hβ0 : -((r : ℝ) * (m - 1 : ℕ)) * β 0 = q.choose 0 := by
    have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [β]; field_simp [hrr.ne', hm1]
  have hβs (j : ℕ) (hj : j + 1 ≤ m - 2) : (1 - (r : ℝ) * (m - (j + 1) : ℕ)) * β j -
      (r : ℝ) * (m - 1 - (j + 1) : ℕ) * β (j + 1) = q.choose (j + 1) := by
    have hnz : -((r : ℝ) * (m - 1 - (j + 1) : ℕ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hrr.ne' (Nat.cast_ne_zero.mpr (by omega)))
    change _ - _ * (((q.choose (j + 1) : ℝ) - _) / _) = _
    rw [sub_eq_add_neg, ← neg_mul, mul_div_cancel₀ _ hnz]; ring
  let rc : ℝ := q.choose (m - 1) - (1 - r) * β (m - 2)
  have hrc : 0 < rc := by
    let u (j : ℕ) := gBin ((r : ℝ)⁻¹ - 1) (m - 1 - j)
    have hur (k : ℕ) (hk : k ≤ m - 2) : -((r : ℝ) * (m - 1 - k : ℕ)) * u k +
        (1 - (r : ℝ) * (m - 1 - k : ℕ)) * u (k + 1) = 0 := by
      simp only [u, gBin]; rw [show m - 1 - k = (m - 1 - (k + 1)) + 1 by omega,
        Nat.factorial_succ, prod_range_succ]
      push_cast; field_simp [show ((m - 1 - (k + 1) : ℕ) : ℝ) + 1 ≠ 0 by positivity, hrr.ne']; ring
    have htel : ∀ K ≤ m - 2, (∑ j ∈ range (K + 1), (q.choose j : ℝ) * u j) =
        -((r : ℝ) * (m - 1 - K : ℕ)) * u K * β K := Nat.rec
      (fun _ => by
        rw [range_one, sum_singleton]
        change (q.choose 0 : ℝ) * u 0 = -((r : ℝ) * (m - 1 - 0 : ℕ)) * u 0 * β 0
        rw [Nat.sub_zero]; linear_combination -u 0 * hβ0)
      fun K ih hK => by
        rw [sum_range_succ, ih (by omega), ← hβs K hK, show m - (K + 1) = m - 1 - K by omega]
        linear_combination β K * hur K (by omega)
    have heq : rc = gBin ((r : ℝ)⁻¹ - 1 + q) (m - 1) := by
      rw [← gBinVand ((r : ℝ)⁻¹ - 1) q (m - 1), sum_range_succ,
        show (∑ x ∈ range (m - 1), (q.choose x : ℝ) * gBin _ (m - 1 - x)) = _ by
          simpa [u, show m - 2 + 1 = m - 1 by omega] using htel (m - 2) le_rfl]
      have hup := hur (m - 2) le_rfl
      simp only [show m - 1 - (m - 2) = 1 by omega, show m - 1 - (m - 2 + 1) = 0 by omega,
        Nat.sub_self, u, gBin, Finset.range_zero, Finset.prod_empty, Nat.factorial_zero,
        Nat.cast_one, inv_one, mul_one] at hup ⊢
      linear_combination -β (m - 2) * hup
    rw [heq]; refine mul_pos (by positivity) (prod_pos fun i hi => ?_)
    have : (i : ℝ) + 1 ≤ q := by
      exact_mod_cast (by have := mem_range.mp hi; rcases hq with rfl | rfl <;> omega : i + 1 ≤ q)
    linarith [inv_pos.mpr hrr]
  refine ⟨∑ k ∈ range (m - 1), C (Complex.ofReal (β k)) * X ^ k, rc / r,
    div_pos hrc hrr, fun x hxr => ?_⟩
  have ht : x ^ r - 1 ≠ 0 := sub_ne_zero.mpr hxr
  have hdt : HasDerivAt (fun z => z ^ r - 1) ((r : ℂ) * x ^ (r - 1)) x := by
    simpa using ((hasDerivAt_id x).pow r).sub_const (1 : ℂ)
  have htm (k : ℕ) (hk : k ∈ range (m - 1)) :
      HasDerivAt (fun z => z * ((Complex.ofReal (β k)) * (z ^ r - 1) ^ k) / (z ^ r - 1) ^ (m - 1))
        ((((1 - (r : ℝ) * (m - 1 - k : ℕ)) * β k : ℝ) : ℂ) / (x ^ r - 1) ^ (m - 1 - k) +
          ((-((r : ℝ) * (m - 1 - k : ℕ)) * β k : ℝ) : ℂ) / (x ^ r - 1) ^ (m - k)) x := by
    have hlt := mem_range.mp hk; set s := m - 1 - k
    refine ((((hasDerivAt_id x).div (hdt.pow s) (pow_ne_zero s ht)).const_mul
      (Complex.ofReal (β k))).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [((continuous_pow r).sub continuous_const).continuousAt.eventually_ne ht]
        with z hzt
      rw [show (z ^ r - 1) ^ (m - 1) = (z ^ r - 1) ^ k * (z ^ r - 1) ^ s by
        rw [← pow_add]; exact congrArg (_ ^ ·) (by omega)]
      change z * (Complex.ofReal (β k) * (z ^ r - 1) ^ k) /
        ((z ^ r - 1) ^ k * (z ^ r - 1) ^ s) = Complex.ofReal (β k) * (z / (z ^ r - 1) ^ s)
      have hk0 : (z ^ r - 1) ^ k ≠ 0 := pow_ne_zero k hzt
      rw [← mul_assoc, mul_comm ((z ^ r - 1) ^ k), mul_div_mul_right _ _ hk0,
        mul_comm z, mul_div_assoc]
    · have h1 : (x ^ r - 1) ^ s = (x ^ r - 1) ^ (s - 1) * (x ^ r - 1) := by
        rw [← pow_succ]; exact congrArg (_ ^ ·) (by omega)
      have hnum : 1 * (x ^ r - 1) ^ s - x * ((s : ℂ) * (x ^ r - 1) ^ (s - 1) *
          ((r : ℂ) * x ^ (r - 1))) = (x ^ r - 1) ^ (s - 1) *
          ((1 - r * s) * (x ^ r - 1) - r * s) := by
        conv_lhs => arg 1; arg 2; rw [h1]
        rw [show x * ((s : ℂ) * (x ^ r - 1) ^ (s - 1) * ((r : ℂ) * x ^ (r - 1))) =
          (x ^ r - 1) ^ (s - 1) * (r * s * (x * x ^ (r - 1))) by ring,
          ← pow_succ', show r - 1 + 1 = r by omega]; ring
      dsimp only [Pi.pow_apply, id]; rw [show m - k = s + 1 by omega, ← pow_mul,
        show (x ^ r - 1) ^ (s * 2) = (x ^ r - 1) ^ (s - 1) * (x ^ r - 1) ^ (s + 1) by
          rw [← pow_add]; exact congrArg (_ ^ ·) (by omega), hnum,
        mul_div_mul_left _ _ (pow_ne_zero (s - 1) ht), pow_succ (x ^ r - 1) s]
      push_cast; field_simp [ht, pow_ne_zero s ht]; ring
  have hqd : HasDerivAt (fun z : ℂ => if q = m then z else 0) (if q = m then 1 else 0) x := by
    split_ifs <;> [exact hasDerivAt_id x; exact hasDerivAt_const x 0]
  have hfn : (fun z => z * eval (z ^ r - 1)
        (∑ k ∈ range (m - 1), C (Complex.ofReal (β k)) * X ^ k) /
      (z ^ r - 1) ^ (m - 1) + if q = m then z else 0) = fun z =>
      (∑ k ∈ range (m - 1), z * (Complex.ofReal (β k) * (z ^ r - 1) ^ k) /
        (z ^ r - 1) ^ (m - 1)) +
      if q = m then z else 0 := by ext; simp [eval_finsetSum, mul_sum, sum_div]
  rw [hfn]; refine ((HasDerivAt.fun_sum htm).fun_add hqd).congr_deriv ?_
  have hbin : x ^ (q * r) / (x ^ r - 1) ^ m =
      (∑ j ∈ range m, (q.choose j : ℂ) / (x ^ r - 1) ^ (m - j)) + if q = m then 1 else 0 := by
    rw [show x ^ (q * r) = (x ^ r - 1 + 1) ^ q by rw [sub_add_cancel, ← pow_mul, mul_comm], add_pow]
    have hf (j : ℕ) (hj : j < m) : (x ^ r - 1) ^ j * 1 ^ (q - j) * q.choose j / (x ^ r - 1) ^ m =
        q.choose j / (x ^ r - 1) ^ (m - j) := by
      rw [one_pow, mul_one, show (x ^ r - 1) ^ m = (x ^ r - 1) ^ j * (x ^ r - 1) ^ (m - j) by
        rw [← pow_add]; exact congrArg (_ ^ ·) (by omega), mul_div_mul_left _ _ (pow_ne_zero j ht)]
    rcases hq with rfl | rfl
    · rw [if_neg (by omega), add_zero, show m - 1 + 1 = m by omega, sum_div]
      exact sum_congr rfl fun j hj => hf j (mem_range.mp hj)
    · rw [if_pos rfl, sum_range_succ, add_div, sum_div, one_pow, mul_one, Nat.choose_self,
        Nat.cast_one, mul_one, div_self (pow_ne_zero q ht)]
      exact congrArg (· + 1) (sum_congr rfl fun j hj => hf j (mem_range.mp hj))
  rw [hbin, sum_add_distrib, show m - 1 = m - 2 + 1 by omega, sum_range_succ _ (m - 2),
    sum_range_succ' _ (m - 2), show m - 2 + 1 = m - 1 by omega]
  have hmid : (∑ k ∈ range (m - 2), (((1 - (r : ℝ) * (m - 1 - k : ℕ)) * β k : ℝ) : ℂ) /
        (x ^ r - 1) ^ (m - 1 - k)) +
      (∑ k ∈ range (m - 2), ((-((r : ℝ) * (m - 1 - (k + 1) : ℕ)) * β (k + 1) : ℝ) : ℂ) /
        (x ^ r - 1) ^ (m - (k + 1))) =
      ∑ k ∈ range (m - 2), (q.choose (k + 1) : ℂ) / (x ^ r - 1) ^ (m - (k + 1)) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk; have hsk := hβs k (by omega)
    rw [show m - 1 - k = m - (k + 1) by omega, ← add_div, ← Complex.ofReal_add]
    exact congrArg (· / _) (by exact_mod_cast (by linarith : (1 - (r : ℝ) * (m - (k + 1) : ℕ)) *
      β k + -((r : ℝ) * (m - 1 - (k + 1) : ℕ)) * β (k + 1) = q.choose (k + 1)))
  have h0c : ((-((r : ℝ) * (m - 1 : ℕ)) * β 0 : ℝ) : ℂ) = q.choose 0 := by exact_mod_cast hβ0
  have hlc : (((1 - (r : ℝ) * (1 : ℕ)) * β (m - 2) : ℝ) : ℂ) = q.choose (m - 1) - rc := by
    simp only [rc, Nat.cast_one, mul_one]; push_cast; ring
  have hcr : ((rc / r : ℝ) : ℂ) * r = rc := by
    push_cast; exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have hrhs : (∑ j ∈ range m, (q.choose j : ℂ) / (x ^ r - 1) ^ (m - j)) =
      q.choose 0 / (x ^ r - 1) ^ m +
      (∑ k ∈ range (m - 2), (q.choose (k + 1) : ℂ) / (x ^ r - 1) ^ (m - (k + 1))) +
      q.choose (m - 1) / (x ^ r - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
    rw [sum_range_succ' _ (d + 1), sum_range_succ _ d]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, show d + 2 - (d + 1) = 1 by omega, pow_one]
    ac_rfl
  rw [hrhs]; simp only [Nat.sub_zero, show m - 1 - (m - 2) = 1 by omega, pow_one, h0c, hlc,
    mul_div_assoc', hcr, sub_div]
  linear_combination hmid
private noncomputable def rtU (N : ℕ) : ℂ := exp (2 * Real.pi * I / N)
open Finset in
private lemma rtUProps {N : ℕ} (hN : 1 ≤ N) :
    (∀ k, (rtU N ^ k) ^ N = 1) ∧ (∀ k < N, ∀ l < N, rtU N ^ k = rtU N ^ l → k = l) ∧
    ∀ x : ℂ, x ^ N ≠ 1 → (N : ℂ) / (x ^ N - 1) = ∑ k ∈ range N, rtU N ^ k / (x - rtU N ^ k) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow (k : ℕ) : (rtU N ^ k) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, rtU, ← exp_nat_mul, mul_div_cancel₀ _ hNc,
      exp_two_pi_mul_I, one_pow]
  have hinj (k : ℕ) (hk : k < N) (l : ℕ) (hl : l < N) (he : rtU N ^ k = rtU N ^ l) : k = l := by
    simp only [rtU, ← exp_nat_mul] at he; obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have h1 : (k : ℂ) - l = m * N := mul_right_cancel₀ hpi
      (by have h := congrArg ((N : ℂ) * ·) hm
          have hd (z : ℂ) : (N : ℂ) * (z * (2 * Real.pi * I / N)) = z * (2 * Real.pi * I) := by
            field_simp [hNc]
          rw [mul_add, hd, hd] at h; linear_combination h)
    have h2 : (k : ℤ) - l = m * N := by exact_mod_cast h1
    rcases lt_trichotomy m 0 with h | rfl | h
    · nlinarith [show m ≤ -1 by omega]
    · omega
    · nlinarith [show 1 ≤ m by omega]
  have hfac : (X ^ N - 1 : ℂ[X]) = ∏ k ∈ range N, (X - C (rtU N ^ k)) := by
    have hdvd : ∀ s : Finset ℕ, s ⊆ range N → (∏ k ∈ s, (X - C (rtU N ^ k))) ∣ X ^ N - 1 :=
      Finset.induction (by simp) fun k s hk ih hs => by
        rw [prod_insert hk]; exact (IsCoprime.prod_right fun l hl =>
          isCoprime_X_sub_C_of_isUnit_sub <| Ne.isUnit <| sub_ne_zero.mpr fun h =>
            hk (hinj k (mem_range.mp (hs (mem_insert_self k s)))
              l (mem_range.mp (hs (mem_insert_of_mem hl))) h ▸ hl)).mul_dvd
          (dvd_iff_isRoot.mpr (by simp [hpow k])) (ih ((Finset.subset_insert k s).trans hs))
    obtain ⟨U, hU⟩ := hdvd _ Finset.Subset.rfl
    have hPm : (∏ k ∈ range N, (X - C (rtU N ^ k))).Monic :=
      monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have hXm : (X ^ N - 1 : ℂ[X]).Monic := monic_X_pow_sub_C 1 (by omega)
    have hU0 : U ≠ 0 := fun h => hXm.ne_zero (by simp [hU, h])
    have hd := congrArg natDegree hU
    rw [show (X ^ N - 1 : ℂ[X]) = X ^ N - C 1 by simp, natDegree_X_pow_sub_C,
      natDegree_mul hPm.ne_zero hU0, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _] at hd
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one] at hd
    have hUC := eq_C_of_natDegree_eq_zero (by omega : U.natDegree = 0)
    have hlc := congrArg leadingCoeff hU
    rw [hXm.leadingCoeff, leadingCoeff_mul, hPm.leadingCoeff, one_mul, hUC, leadingCoeff_C] at hlc
    rw [hU, hUC, ← hlc, C_1, mul_one]
  refine ⟨hpow, hinj, fun x hx => ?_⟩
  have hxn := sub_ne_zero.mpr hx
  have hdp : ∀ s : Finset ℕ, eval x (derivative (∏ k ∈ s, (X - C (rtU N ^ k)))) =
      ∑ k ∈ s, ∏ j ∈ s.erase k, (x - rtU N ^ j) :=
    Finset.induction (by simp) fun a s ha ih => by
      simp only [prod_insert ha, derivative_mul, derivative_sub, derivative_X, derivative_C,
        sub_zero, one_mul, eval_add, eval_mul, ih, eval_prod, eval_sub, eval_X, eval_C,
        sum_insert ha, erase_insert ha, mul_sum]
      exact congrArg _ (sum_congr rfl fun k hk => by
        rw [erase_insert_of_ne fun h : a = k => ha (h ▸ hk),
          Finset.prod_insert (fun h => ha (mem_of_mem_erase h))])
  have hld : (N : ℂ) * x ^ (N - 1) / (x ^ N - 1) = ∑ k ∈ range N, (x - rtU N ^ k)⁻¹ := by
    have hd := congrArg (fun P => eval x (derivative P)) hfac
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C,
      eval_pow, eval_X, hdp] at hd
    rw [hd, sum_div]; refine sum_congr rfl fun k hk => ?_
    have hpx : x ^ N - 1 = (x - rtU N ^ k) * ∏ l ∈ (range N).erase k, (x - rtU N ^ l) := by
      have := congrArg (eval x) hfac; rw [eval_sub, eval_pow, eval_X, eval_one,
        ← mul_prod_erase _ _ hk] at this; simpa [eval_prod] using this
    rw [hpx, mul_comm (x - _), ← div_div, div_self fun h => hxn (by simp [hpx, h]), one_div]
  have h1 : x * ((N : ℂ) * x ^ (N - 1) / (x ^ N - 1)) - N = (N : ℂ) / (x ^ N - 1) := by
    have hxx : x * x ^ (N - 1) = x ^ N := by rw [← pow_succ', show N - 1 + 1 = N by omega]
    field_simp [hxn]; rw [hxx]; ring
  rw [← h1, hld, mul_sum, show (N : ℂ) = ∑ _ ∈ range N, (1 : ℂ) by simp, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by
    field_simp [sub_ne_zero.mpr fun h : x = _ => hx (h ▸ hpow k)]; ring
private lemma ratPole {A B : ℂ[X]} (hB : B ≠ 0) (hcop : IsCoprime A B) {p : ℂ}
    (hp : eval p B = 0) : ∃ B₁ W : ℂ[X], 1 ≤ B.rootMultiplicity p ∧
      B = (X - C p) ^ B.rootMultiplicity p * B₁ ∧ eval p B₁ ≠ 0 ∧ eval p W ≠ 0 ∧
      derivative A * B - A * derivative B = (X - C p) ^ (B.rootMultiplicity p - 1) * W := by
  set mb := B.rootMultiplicity p
  have hmb : 1 ≤ mb := Nat.succ_le_of_lt ((rootMultiplicity_pos hB).mpr hp)
  obtain ⟨B₁, hBf, hB₁d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB p
  have hB₁p : eval p B₁ ≠ 0 := fun h => hB₁d (dvd_iff_isRoot.mpr h)
  have hAp : eval p A ≠ 0 := fun h0 => by
    obtain ⟨u, v, huv⟩ := hcop; simpa [h0, hp] using congrArg (eval p) huv
  refine ⟨B₁, (X - C p) * (derivative A * B₁ - A * derivative B₁) - C (mb : ℂ) * A * B₁,
    hmb, hBf, hB₁p, by simp [hAp, hB₁p]; omega, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, mb = k + 1 := ⟨mb - 1, by omega⟩
  rw [show B = (X - C p) ^ (k + 1) * B₁ from hk ▸ hBf, hk, Nat.add_sub_cancel]
  cases k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul, Nat.cast_one, map_one]; ring
  | succ j =>
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, Nat.add_sub_cancel, C_eq_natCast]
    push_cast; rw [pow_succ (X - C p) (j + 1), pow_succ (X - C p) j]; ring
open Finset in
private lemma f5NoRat :
    let Dp : ℤ[X] := (1 + 3 * X) ^ 5 * (1 - 84 * X) ^ 2
    let Q₀ : ℤ[X] := 25 * X - 1290 * X ^ 2 + 6710 * X ^ 3 - 2106835 * X ^ 4 +
      29099859 * X ^ 5 - 156944552 * X ^ 6 - 195668816 * X ^ 7
    let Ep : ℤ[X] := (845 - 945 * X) * Dp - 841 * Q₀
    let Rp : ℤ[X] := -24 * Dp ^ 2 * Ep + 24505 * Dp ^ 3
    ¬ ∃ r ∈ ratSubfield 0, meroDeriv 0 r =
      polyMeroHom 0 (Rp.map (Int.castRingHom ℂ)) /
        polyMeroHom 0 (Ep.map (Int.castRingHom ℂ) ^ 3) := by
  intro Dp Q₀ Ep Rp ⟨r, hr, heq⟩
  let ι := Int.castRingHom ℂ; let qz := Int.castRingHom ℚ; let p11 := Int.castRingHom (ZMod 11)
  have h11 : (11 : ZMod 11) = 0 := ZMod.natCast_self 11
  have h11p : (11 : (ZMod 11)[X]) = 0 := by
    simpa only [map_ofNat, C_0] using congrArg (C : ZMod 11 →+* (ZMod 11)[X]) h11
  have hnz (a : ℕ) (h1 : 1 ≤ a) (h2 : a < 11) : (a : ZMod 11) ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a 11).mp h0)) (by omega)
  have hu3 : IsUnit (3 : ZMod 11) := IsUnit.of_mul_eq_one 4
    (by rw [show (3 : ZMod 11) * 4 = (11 : ZMod 11) + 1 by norm_num, h11, zero_add])
  have hu2 : IsUnit (2 : ZMod 11) := IsUnit.of_mul_eq_one 6
    (by rw [show (2 : ZMod 11) * 6 = (11 : ZMod 11) + 1 by norm_num, h11, zero_add])
  have hrm (a b q : ℕ) [a.AtLeastTwo] (h : a = 11 * q + b) :
      (OfNat.ofNat a : (ZMod 11)[X]) = (b : (ZMod 11)[X]) := by
    have : ((a : ℕ) : (ZMod 11)[X]) = b := by
      rw [h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h11p, zero_mul, zero_add]
    exact this
  have hm0 {P Q U : (ZMod 11)[X]} (h : P - Q = 11 * U) : P = Q :=
    sub_eq_zero.mp (by rw [h, h11p, zero_mul])
  let D1 : (ZMod 11)[X] := (1 + 3 * X) ^ 5 * (1 + 4 * X) ^ 2
  have hDp1 : Dp.map p11 = D1 := by
    simp only [Dp, D1, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_X]
    rw [hm0 (U := -8 * X) (by ring : (1 - 84 * X : (ZMod 11)[X]) - (1 + 4 * X) = _)]
  let E1 : (ZMod 11)[X] :=
    9 + 6 * X + 4 * X ^ 2 + 10 * X ^ 3 + 10 * X ^ 4 + 8 * X ^ 5 + 5 * X ^ 6 + 9 * X ^ 7 + 5 * X ^ 8
  have hEp1 : Ep.map p11 = E1 := by
    have hQ1 : Q₀.map p11 = 3 * X - 3 * X ^ 2 - 5 * X ^ 4 + 8 * X ^ 5 - 6 * X ^ 6 - 2 * X ^ 7 := by
      simp only [Q₀, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_ofNat, Polynomial.map_X, hrm 25 3 2 (by norm_num),
        hrm 1290 3 117 (by norm_num), hrm 6710 0 610 (by norm_num),
        hrm 2106835 5 191530 (by norm_num), hrm 29099859 8 2645441 (by norm_num),
        hrm 156944552 6 14267686 (by norm_num), hrm 195668816 2 17788074 (by norm_num)]
      push_cast; ring
    simp only [Ep, Polynomial.map_sub, Polynomial.map_mul, hDp1, hQ1, Polynomial.map_ofNat,
      Polynomial.map_X, hrm 845 9 76 (by norm_num),
      hrm 945 10 85 (by norm_num), hrm 841 5 76 (by norm_num)]
    exact hm0 (U := 16 * X + 165 * X ^ 2 + 800 * X ^ 3 + 2160 * X ^ 4 + 2739 * X ^ 5 -
      199 * X ^ 6 - 4477 * X ^ 7 - 3535 * X ^ 8)
      (by dsimp only [D1, E1]; generalize (X : (ZMod 11)[X]) = x; ring)
  have hE18 : E1.coeff 8 ≠ 0 := by
    simpa [E1, coeff_ofNat_mul, coeff_X_pow, coeff_X] using hnz 5 (by omega) (by omega)
  have hu5 : IsUnit (5 : ZMod 11) := IsUnit.of_mul_eq_one 9
    (by rw [show (5 : ZMod 11) * 9 = 4 * (11 : ZMod 11) + 1 by norm_num, h11, mul_zero, zero_add])
  have hE10 : E1 ≠ 0 := fun h => hE18 (by simp [h])
  have hcop11 : IsCoprime E1 (derivative E1) :=
    ⟨9 + 7 * X + 6 * X ^ 3 + 10 * X ^ 4 + 10 * X ^ 5 + 8 * X ^ 6,
     5 + 5 * X + 3 * X ^ 2 + 8 * X ^ 3 + 3 * X ^ 4 + X ^ 5 + X ^ 6 + 10 * X ^ 7, by
      rw [show derivative E1 =
          6 + 8 * X + 8 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 8 * X ^ 5 + 8 * X ^ 6 + 7 * X ^ 7 from
        hm0 (U := 2 * X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 5 * X ^ 6 + 3 * X ^ 7)
          (by dsimp only [E1]; simp only [derivative_add, derivative_mul, derivative_pow,
                derivative_X, derivative_ofNat, mul_one, zero_mul, zero_add,
                Polynomial.C_eq_natCast]; push_cast; generalize (X : (ZMod 11)[X]) = x; ring)]
      exact hm0 (U := 10 + 17 * X + 16 * X ^ 2 + 29 * X ^ 3 + 42 * X ^ 4 + 46 * X ^ 5 +
        48 * X ^ 6 + 56 * X ^ 7 + 57 * X ^ 8 + 48 * X ^ 9 + 39 * X ^ 10 + 31 * X ^ 11 +
        25 * X ^ 12 + 19 * X ^ 13 + 10 * X ^ 14)
        (by dsimp only [E1]; generalize (X : (ZMod 11)[X]) = x; ring)⟩
  have hdl (a b : ℤ) : (C a + C b * X : ℤ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X.le))
  have hDpd : Dp.natDegree ≤ 7 := natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_pow_le.trans (Nat.mul_le_mul_left 5
      (by simpa only [map_one, map_ofNat] using hdl 1 3)))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left 2
      (by simpa only [map_one, map_neg, map_ofNat, neg_mul, ← sub_eq_add_neg]
            using hdl 1 (-84)))))
  have hE1d : E1.natDegree = 8 := le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      have hx (j : ℕ) (h : j ≤ 8) : (X ^ j : (ZMod 11)[X]).coeff k = 0 := by
        rw [coeff_X_pow, if_neg (by omega)]
      have h9 : (9 : (ZMod 11)[X]).coeff k = 0 := by
        rw [← map_ofNat C 9, coeff_C, if_neg (by omega)]
      simp only [E1, coeff_add, coeff_ofNat_mul, h9, coeff_X, if_neg (by omega : 1 ≠ k),
        hx 2 (by omega), hx 3 (by omega), hx 4 (by omega), hx 5 (by omega), hx 6 (by omega),
        hx 7 (by omega), hx 8 (by omega), mul_zero, add_zero])
    (le_natDegree_of_ne_zero hE18)
  have hE1u : IsUnit E1.leadingCoeff := by
    rw [leadingCoeff, hE1d]
    simpa [E1, coeff_ofNat_mul, coeff_X_pow, coeff_X] using hu5
  have hE1m {P : (ZMod 11)[X]} (hP : P ≠ 0) :
      (E1 * P).natDegree = 8 + P.natDegree ∧ E1 * P ≠ 0 := by
    have hlc : E1.leadingCoeff * P.leadingCoeff ≠ 0 := fun h0 =>
      leadingCoeff_ne_zero.mpr hP (hE1u.mul_left_cancel (h0.trans (mul_zero _).symm))
    exact ⟨(natDegree_mul' hlc).trans (by rw [hE1d]), fun h => hlc (by
      rw [← coeff_mul_degree_add_degree, h, coeff_zero])⟩
  have hcanE {P Q : (ZMod 11)[X]} (h : P * E1 = Q * E1) : P = Q := by
    by_contra hne; exact (hE1m (sub_ne_zero.mpr hne)).2 (by linear_combination h)
  have hEpd : Ep.natDegree = 8 := le_antisymm ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (by simpa [sub_eq_add_neg] using hdl 845 (-945)) hDpd))
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      have hx (j : ℕ) (h : j ≤ 7) : (X ^ j : ℤ[X]).coeff k = 0 := by
        rw [coeff_X_pow, if_neg (by omega)]
      simp only [Q₀, coeff_ofNat_mul, coeff_sub, coeff_add, coeff_X, if_neg (by omega : 1 ≠ k),
        hx 2 (by omega), hx 3 (by omega), hx 4 (by omega), hx 5 (by omega),
        hx 6 (by omega), hx 7 (by omega), mul_zero, add_zero, sub_zero])))
    (le_of_not_gt fun h => hE18 (by rw [← hEp1, coeff_map, coeff_eq_zero_of_natDegree_lt h]; rfl))
  set Ec := Ep.map ι; set Rc := Rp.map ι
  have hEcd : Ec.natDegree = 8 := (natDegree_map_eq_of_injective ι.injective_int Ep).trans hEpd
  have hEc0 : Ec ≠ 0 := fun h => by simp [h] at hEcd
  have hRcd : Rc.natDegree ≤ 22 := natDegree_map_le.trans <| (natDegree_add_le _ _).trans <| max_le
    (natDegree_mul_le.trans (Nat.add_le_add (by
      rw [show (-24 * Dp ^ 2 : ℤ[X]) = C (-24) * Dp ^ 2 by simp]
      exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))) hEpd.le))
    (by rw [show (24505 * Dp ^ 3 : ℤ[X]) = C 24505 * Dp ^ 3 by simp]
        exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega)))
  obtain ⟨A, B, hB0, hcop, hrAB⟩ := rat_coprime_repr 0 (r := r) hr
  rw [hrAB, rat_deriv_poly_div, poly_div_eq_iff 0 (pow_ne_zero 2 hB0) (pow_ne_zero 3 hEc0)] at heq
  obtain ⟨K, hK⟩ : B ∣ Ec ^ 3 := by
    rw [poly_eq_lead_mul_prod_roots B hB0]
    refine (isUnit_C.mpr (leadingCoeff_ne_zero.mpr hB0).isUnit).mul_left_dvd.mpr ?_
    suffices ∀ s : Finset ℂ, s ⊆ B.roots.toFinset →
        (∏ p ∈ s, (X - C p) ^ B.rootMultiplicity p) ∣ Ec ^ 3 from this _ Finset.Subset.rfl
    refine Finset.induction (by simp) fun p s hp ih hs => ?_
    rw [prod_insert hp]; refine (IsCoprime.prod_right fun q hq =>
      (isCoprime_X_sub_C_of_isUnit_sub <| Ne.isUnit <| sub_ne_zero.mpr fun h : p = q =>
        hp (h ▸ hq)).pow).mul_dvd ?_ (ih ((Finset.subset_insert p s).trans hs))
    obtain ⟨B₁, W, hmb, hBf, -, hWp, hWf⟩ :=
      ratPole hB0 hcop ((mem_roots hB0).mp (Multiset.mem_toFinset.mp (hs (mem_insert_self p s))))
    have hW0 : W ≠ 0 := fun h => hWp (by simp [h])
    set mb := B.rootMultiplicity p
    have hX0 := pow_ne_zero (mb - 1) (X_sub_C_ne_zero p)
    have hle := (le_rootMultiplicity_iff (mul_ne_zero (mul_ne_zero hX0 hW0)
      (pow_ne_zero 3 hEc0))).mpr ⟨Rc * B₁ ^ 2, by
        have h1 : (X - C p) ^ (2 * mb) * (Rc * B₁ ^ 2) = Rc * B ^ 2 := by rw [hBf]; ring
        rw [h1, ← heq, hWf]⟩
    rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hX0 hW0) (pow_ne_zero 3 hEc0)),
      rootMultiplicity_mul (mul_ne_zero hX0 hW0), rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero hWp] at hle
    exact (pow_dvd_pow _ (show B.rootMultiplicity p ≤ (Ec ^ 3).rootMultiplicity p by omega)).trans
      (pow_rootMultiplicity_dvd (Ec ^ 3) p)
  let A₀ := A * K; let A₁ := A₀ - C (A₀.coeff 24 / Ec.leadingCoeff ^ 3) * Ec ^ 3
  have hA₁ : derivative A₁ * Ec - 3 * A₁ * derivative Ec = Rc * Ec := by
    have hd3 : derivative (Ec ^ 3) = 3 * Ec ^ 2 * derivative Ec := by
      rw [show Ec ^ 3 = Ec * (Ec * Ec) by ring, derivative_mul, derivative_mul]; ring
    have h0 : derivative A₀ * Ec - 3 * A₀ * derivative Ec = Rc * Ec :=
      mul_right_cancel₀ (pow_ne_zero 5 hEc0) <| by
        have h1 : (derivative A₀ * Ec ^ 3 - A₀ * derivative (Ec ^ 3)) * Ec ^ 3 =
            Rc * (Ec ^ 3) ^ 2 := by
          simp only [A₀, hK, derivative_mul] at heq ⊢; linear_combination K ^ 2 * heq
        rw [hd3] at h1; linear_combination h1
    simp only [A₁, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, hd3]
    linear_combination h0
  have hA₁d : A₁.natDegree ≤ 23 := by
    by_contra hgt; set d := A₁.natDegree
    have hA10 : A₁ ≠ 0 := fun h => hgt (by simp [d, h])
    have hd25 : 25 ≤ d := by
      by_contra h; refine leadingCoeff_ne_zero.mpr hA10 ?_
      have h3d : (Ec ^ 3).natDegree = 24 := by rw [natDegree_pow, hEcd]
      rw [leadingCoeff, show A₁.natDegree = 24 by omega]
      simp only [A₁, coeff_sub, coeff_C_mul]
      rw [show (Ec ^ 3).coeff 24 = (Ec ^ 3).leadingCoeff by rw [leadingCoeff, h3d],
        leadingCoeff_pow, div_mul_cancel₀ _ (pow_ne_zero 3 (leadingCoeff_ne_zero.mpr hEc0)),
        sub_self]
    have hc := congrArg (fun P => P.coeff (d - 1 + 8)) hA₁
    have hdA : (derivative A₁).natDegree ≤ d - 1 := natDegree_derivative_le A₁
    have hdE : (derivative Ec).natDegree ≤ 7 := (natDegree_derivative_le Ec).trans (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega)), coeff_sub,
      coeff_mul_top hdA hEcd.le,
      show (3 * A₁ * derivative Ec).coeff (d - 1 + 8) = 3 * (A₁ * derivative Ec).coeff (d + 7) by
        rw [← map_ofNat C 3, mul_assoc, coeff_C_mul, show d - 1 + 8 = d + 7 by omega],
      coeff_mul_top le_rfl hdE, coeff_derivative,
      show d - 1 + 1 = d by omega, show Ec.coeff 8 = Ec.leadingCoeff by rw [leadingCoeff, hEcd],
      show (derivative Ec).coeff 7 = 8 * Ec.leadingCoeff by
        rw [coeff_derivative, leadingCoeff, hEcd]; ring] at hc
    exact mul_ne_zero (fun h : (d : ℂ) - 24 = 0 => absurd (Nat.cast_injective (R := ℂ)
      (by linear_combination h : (d : ℂ) = (24 : ℕ))) (by omega))
      (mul_ne_zero (leadingCoeff_ne_zero.mpr hA10) (leadingCoeff_ne_zero.mpr hEc0))
      (by rw [show A₁.coeff d = A₁.leadingCoeff from rfl,
            Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one] at hc
          linear_combination hc)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  let pr (P : ℂ[X]) : ℚ[X] := ∑ k ∈ range (P.natDegree + 1), C (π (P.coeff k)) * X ^ k
  have hpc (P : ℂ[X]) (k : ℕ) : (pr P).coeff k = π (P.coeff k) := by
    simp only [pr, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    by_cases hk : k < P.natDegree + 1
    · rw [if_pos hk]
    · rw [if_neg hk, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hpq (q : ℚ) (x : ℂ) : π (q * x) = q * π x := by simpa [Algebra.smul_def] using π.map_smul q x
  have hpm (P : ℂ[X]) (Z : ℤ[X]) : pr (P * Z.map ι) = pr P * Z.map qz := by
    ext k; simp only [hpc, coeff_mul, map_sum, coeff_map, eq_intCast]
    exact sum_congr rfl fun ij _ => by simpa [mul_comm] using hpq (Z.coeff ij.2) (P.coeff ij.1)
  let Q1 := pr A₁; let S := range 24; let m : ℕ := ∏ k ∈ S, (Q1.coeff k).den
  let Az : ℤ[X] := ∑ k ∈ S, C ((Q1.coeff k).num * ↑(∏ j ∈ S.erase k, (Q1.coeff j).den)) * X ^ k
  have hAz : C (m : ℚ) * Q1 = Az.map qz := by
    ext k; simp only [Az, S, coeff_C_mul, coeff_map, finsetSum_coeff, coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    by_cases hk : k < 24
    · rw [if_pos hk, eq_intCast,
        show (m : ℚ) = (Q1.coeff k).den * ↑(∏ j ∈ S.erase k, (Q1.coeff j).den) by
          dsimp [m]; rw [← mul_prod_erase S _ (mem_range.mpr hk), Nat.cast_mul]]
      push_cast; rw [mul_right_comm, mul_comm ((Q1.coeff k).den : ℚ), Rat.mul_den_eq_num]
    · rw [if_neg hk, map_zero, show Q1.coeff k = 0 from
        (hpc A₁ k).trans (by rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]), mul_zero]
  have hAz_eq : derivative Az * Ep - 3 * Az * derivative Ep = C (m : ℤ) * Rp * Ep := by
    have h := congrArg pr hA₁
    rw [show pr (derivative A₁ * Ec - 3 * A₁ * derivative Ec) =
        pr (derivative A₁ * Ec) - pr (3 * A₁ * (derivative Ep).map ι) by
          ext; simp [Ec, hpc, derivative_map, mul_assoc],
      hpm, hpm, hpm, ← derivative_map, show pr (derivative A₁) = derivative Q1 by
        ext k; simpa [Q1, hpc, coeff_derivative, mul_comm] using hpq (k + 1 : ℕ) (A₁.coeff (k + 1)),
      show pr (3 * A₁) = 3 * Q1 by
        ext k; simpa [Q1, ← map_ofNat C 3, coeff_C_mul, hpc] using hpq 3 (A₁.coeff k),
      show pr Rc = Rp.map qz by
        ext k; simpa [Rc, qz, hpc, coeff_map] using LinearMap.congr_fun hπ (Rp.coeff k)] at h
    refine Polynomial.map_injective qz Int.cast_injective ?_
    have h2 := congrArg (C (m : ℚ) * ·) h
    rw [mul_sub, ← mul_assoc, show C (m : ℚ) * derivative Q1 = derivative (Az.map qz) by
      rw [← hAz, derivative_mul, derivative_C, zero_mul, zero_add],
      show C (m : ℚ) * (3 * Q1 * derivative (Ep.map qz)) =
        3 * (C (m : ℚ) * Q1) * derivative (Ep.map qz) by ring, hAz] at h2
    rw [show C (m : ℤ) = (m : ℤ[X]) from map_natCast C m]
    rw [show C (m : ℚ) = (m : ℚ[X]) from map_natCast C m] at h2
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
      Polynomial.map_ofNat, derivative_map] at h2 ⊢; linear_combination h2
  have hdvd1 {c : ZMod 11} (hc : IsUnit c) {F : (ZMod 11)[X]}
      (hF : derivative F * E1 = C c * F * derivative E1) : E1 ∣ F :=
    (IsUnit.dvd_mul_left (isUnit_C.mpr hc)).mp
      (hcop11.dvd_of_dvd_mul_right ⟨derivative F, by linear_combination -hF⟩)
  have hred : ∀ (n : ℕ) (Z : ℤ[X]), 0 < n → Z.natDegree ≤ 23 →
      derivative Z * Ep - 3 * Z * derivative Ep = C (n : ℤ) * Rp * Ep →
      ∃ (M : ℕ) (Z' : ℤ[X]), (M : ZMod 11) ≠ 0 ∧
        derivative Z' * Ep - 3 * Z' * derivative Ep = C (M : ℤ) * Rp * Ep := fun n => by
    induction n using Nat.strong_induction_on with | h n ihn =>
    intro Z hn hZd heqn; by_cases hn0 : (n : ZMod 11) = 0
    · have h1 : derivative (Z.map p11) * E1 = C 3 * Z.map p11 * derivative E1 := by
        have hm := congrArg (Polynomial.map p11)
          ((show C (n : ℤ) = (n : ℤ[X]) from map_natCast C n) ▸ heqn)
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
          Polynomial.map_ofNat, ← derivative_map, hEp1] at hm
        rw [← Polynomial.C_eq_natCast, hn0, map_zero, zero_mul, zero_mul] at hm
        rw [map_ofNat C 3]; exact sub_eq_zero.mp hm
      obtain ⟨U₁, hU₁⟩ := hdvd1 hu3 h1
      have h2 : derivative U₁ * E1 = C 2 * U₁ * derivative E1 := hcanE <| by
        rw [hU₁, derivative_mul, map_ofNat C 3] at h1; rw [map_ofNat C 2]; linear_combination h1
      obtain ⟨U₂, hU₂⟩ := hdvd1 hu2 h2
      obtain ⟨U₃, hU₃⟩ := hdvd1 isUnit_one (F := U₂) (hcanE
        (by rw [hU₂, derivative_mul, map_ofNat C 2] at h2; rw [C_1]; linear_combination h2))
      have hZ0 : Z.map p11 = 0 := by
        by_contra hne; have hU3 : U₃ ≠ 0 := fun h => hne (by simp [hU₁, hU₂, hU₃, h])
        obtain ⟨d3, n3⟩ := hE1m hU3; obtain ⟨d2, n2⟩ := hE1m n3; obtain ⟨d1, -⟩ := hE1m n2
        have h24 : 24 ≤ (Z.map p11).natDegree := by rw [hU₁, hU₂, hU₃, d1, d2, d3]; omega
        exact absurd (h24.trans natDegree_map_le) (by omega)
      obtain ⟨k, rfl⟩ := (ZMod.natCast_eq_zero_iff n 11).mp hn0
      let Z₁ : ℤ[X] := ∑ j ∈ S, C (Z.coeff j / 11) * X ^ j
      have hZZ : Z = C 11 * Z₁ := by
        ext j; simp only [Z₁, S, coeff_C_mul, finsetSum_coeff, coeff_X_pow, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_range]
        by_cases hj : j < 24
        · rw [if_pos hj]; exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
            (by simpa [coeff_map] using congrArg (·.coeff j) hZ0))).symm
        · rw [if_neg hj, coeff_eq_zero_of_natDegree_lt (by omega)]
      refine ihn k (by omega) Z₁ (by omega) (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
        simp only [Z₁, S, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_range, if_neg (show ¬ j < 24 by omega)])
        (mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (11 : ℤ) ≠ 0)) ?_)
      rw [hZZ, derivative_mul, derivative_C, zero_mul, zero_add, Nat.cast_mul, C_mul,
        Nat.cast_ofNat] at heqn
      linear_combination heqn
    · exact ⟨n, Z, hn0, heqn⟩
  obtain ⟨M, Z', hM0, hZ'⟩ := hred m Az (prod_pos fun _ _ => Rat.den_pos _)
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      simp only [Az, S, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range, if_neg (show ¬ k < 24 by omega)]) hAz_eq
  have hmod : derivative (Z'.map p11) * E1 - 3 * Z'.map p11 * derivative E1 =
      C (M : ZMod 11) * Rp.map p11 * E1 := by
    have hm := congrArg (Polynomial.map p11)
      ((show C (M : ℤ) = (M : ℤ[X]) from map_natCast C M) ▸ hZ')
    simpa only [hEp1, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
      Polynomial.map_ofNat, ← derivative_map, C_eq_natCast] using hm
  obtain ⟨W, hW⟩ : E1 ∣ Z'.map p11 := (IsUnit.dvd_mul_left (isUnit_C.mpr hu3)).mp
    (hcop11.dvd_of_dvd_mul_right ⟨derivative (Z'.map p11) - C (M : ZMod 11) * Rp.map p11, by
      rw [map_ofNat C 3]; linear_combination -hmod⟩)
  have hWeq : derivative W * E1 - 2 * W * derivative E1 = C (M : ZMod 11) * Rp.map p11 :=
    hcanE (by rw [hW, derivative_mul] at hmod; linear_combination hmod)
  set Ws := W.comp (X - 1); set Es := E1.comp (X - 1); set Rs := (Rp.map p11).comp (X - 1)
  have hWseq : derivative Ws * Es - 2 * Ws * derivative Es = C (M : ZMod 11) * Rs := by
    have hd (P : (ZMod 11)[X]) : derivative (P.comp (X - 1)) = (derivative P).comp (X - 1) := by
      simp [derivative_comp]
    have hc := congrArg (·.comp (X - 1)) hWeq
    simpa only [Ws, Es, Rs, sub_comp, mul_comp, C_comp, ofNat_comp, Nat.cast_ofNat, ← hd]
      using hc
  let Ebs : (ZMod 11)[X] := 10 * X + 2 * X ^ 2 + 7 * X ^ 3
  let Rbs : (ZMod 11)[X] := 2 + 2 * X + 5 * X ^ 2
  let dEb : (ZMod 11)[X] := 10 + 4 * X + 10 * X ^ 2
  obtain ⟨Ue, hUe⟩ : ∃ Ue, Es = Ebs + X ^ 4 * Ue :=
    ⟨3 + 8 * X + 5 * X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4, hm0
      (U := X - 2 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 - 11 * X ^ 5 + 7 * X ^ 6 - 3 * X ^ 7)
      (by dsimp only [Es, E1, Ebs]
          simp only [add_comp, mul_comp, pow_comp, X_comp, ofNat_comp]
          generalize (X : (ZMod 11)[X]) = x; ring)⟩
  obtain ⟨Ur, hUr⟩ : ∃ Ur, Rs = Rbs + X ^ 3 * Ur := by
    let Dbs : (ZMod 11)[X] := 9 + 2 * X + 8 * X ^ 2
    have hUd : D1.comp (X - 1) = Dbs + X ^ 3 * (7 + 7 * X + 7 * X ^ 3 + 5 * X ^ 4) := hm0
      (U := -27 + 266 * X - 1160 * X ^ 2 + 2803 * X ^ 3 - 4067 * X ^ 4 + 3537 * X ^ 5 -
        1709 * X ^ 6 + 353 * X ^ 7)
      (by dsimp only [D1, Dbs]
          simp only [mul_comp, pow_comp, add_comp, one_comp, ofNat_comp, X_comp]
          generalize (X : (ZMod 11)[X]) = x; ring)
    have hR1 : Rp.map p11 = 9 * D1 ^ 2 * E1 + 8 * D1 ^ 3 := by
      simp only [Rp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
        Polynomial.map_pow, Polynomial.map_ofNat, hDp1, hEp1, hrm 24 2 2 (by norm_num),
        hrm 24505 8 2227 (by norm_num)]
      exact hm0 (U := -(D1 ^ 2 * E1))
        (by generalize D1 = d, E1 = e; ring)
    have h0 : 9 * Dbs ^ 2 * Ebs + 8 * Dbs ^ 3 = Rbs + X ^ 3 *
        (26047 + 22404 * X + 18732 * X ^ 2 + 7264 * X ^ 3 + 4032 * X ^ 4) :=
      hm0 (U := 530 + 1016 * X + 1919 * X ^ 2)
        (by dsimp only [Dbs, Ebs, Rbs]; generalize (X : (ZMod 11)[X]) = x; ring)
    have hEs' : E1.comp (X - 1) = Ebs + X ^ 4 * Ue := hUe
    simp only [Rs, hR1, add_comp, mul_comp, pow_comp, ofNat_comp, hUd, hEs']
    set tD : (ZMod 11)[X] := 7 + 7 * X + 7 * X ^ 3 + 5 * X ^ 4
    set t0 : (ZMod 11)[X] := 26047 + 22404 * X + 18732 * X ^ 2 + 7264 * X ^ 3 + 4032 * X ^ 4
    exact ⟨t0 + 9 * X * Dbs ^ 2 * Ue + 9 * (2 * Dbs + X ^ 3 * tD) * tD * (Ebs + X ^ 4 * Ue) +
      8 * (3 * Dbs ^ 2 + 3 * X ^ 3 * Dbs * tD + X ^ 6 * tD ^ 2) * tD, by linear_combination h0⟩
  have hdEs : derivative Es = dEb + X ^ 3 * (4 * Ue + X * derivative Ue) := by
    rw [hUe, derivative_add, derivative_mul, derivative_pow, derivative_X, mul_one,
      show (4 - 1 : ℕ) = 3 from rfl, Polynomial.C_eq_natCast, Nat.cast_ofNat,
      show derivative Ebs = dEb from hm0 (U := X ^ 2)
        (by dsimp only [Ebs, dEb]; simp only [derivative_add, derivative_mul, derivative_pow,
              derivative_X, derivative_ofNat, mul_one, zero_mul, zero_add,
              Polynomial.C_eq_natCast]; push_cast; ring)]
    ring
  have hcf (k : ℕ) (hk : k < 3) :
      (derivative Ws * Ebs - C 2 * (Ws * dEb)).coeff k = (M : ZMod 11) * Rbs.coeff k := by
    have hxk (U : (ZMod 11)[X]) : (X ^ 3 * U).coeff k = 0 := by
      rw [coeff_X_pow_mul']; exact if_neg (by omega)
    have h := congrArg (·.coeff k) hWseq
    rw [hdEs, hUe, hUr, show derivative Ws * (Ebs + X ^ 4 * Ue) -
        2 * Ws * (dEb + X ^ 3 * (4 * Ue + X * derivative Ue)) =
        (derivative Ws * Ebs - C 2 * (Ws * dEb)) +
        X ^ 3 * (X * derivative Ws * Ue - 2 * Ws * (4 * Ue + X * derivative Ue)) by
          rw [map_ofNat C 2]; ring,
      show C (M : ZMod 11) * (Rbs + X ^ 3 * Ur) =
        C (M : ZMod 11) * Rbs + X ^ 3 * (C (M : ZMod 11) * Ur) by ring] at h
    simp only [coeff_add, hxk, add_zero, coeff_C_mul] at h
    exact h
  have hc0 := hcf 0 (by omega); have hc1 := hcf 1 (by omega); have hc2 := hcf 2 (by omega)
  have hs1 (g : ℕ × ℕ → ZMod 11) : ∑ x ∈ antidiagonal 1, g x = g (0, 1) + g (1, 0) := by
    rw [show antidiagonal 1 = {(0, 1), (1, 0)} from rfl]; simp
  have hs2 (g : ℕ × ℕ → ZMod 11) :
      ∑ x ∈ antidiagonal 2, g x = g (0, 2) + (g (1, 1) + g (2, 0)) := by
    rw [show antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl]; simp
  have hcof (a : ℕ) [a.AtLeastTwo] (k : ℕ) : (OfNat.ofNat a : (ZMod 11)[X]).coeff k =
      if k = 0 then OfNat.ofNat a else 0 := by rw [← map_ofNat C a, coeff_C]
  simp only [coeff_sub, coeff_mul, Nat.antidiagonal_zero, sum_singleton, hs1, hs2,
    coeff_derivative, Ebs, dEb, Rbs, coeff_add, coeff_X_pow, coeff_X, hcof]
    at hc0 hc1 hc2
  norm_num at hc0 hc1 hc2
  have h3M : (3 : ZMod 11) * (M : ZMod 11) = 0 := by
    linear_combination hc0 - 5 * hc1 + hc2 - 4 * Ws.coeff 1 * h11
  exact hM0 (hu3.mul_left_cancel (h3M.trans (mul_zero 3).symm))
open Finset in
private lemma hiPoles (P₀ : ℂ[X]) (S : Finset ℂ) (m : ℂ → ℕ) (cf : ℂ → ℕ → ℂ) :
    ∃ r ∈ ratSubfield 0, meroDeriv 0 r = toMero 0 (fun z => eval z P₀) +
      ∑ p ∈ S, ∑ j ∈ Icc 2 (m p), toMero 0 (fun _ => cf p j) / toMero 0 (fun z => z - p) ^ j := by
  have hD := meroDeriv_isFieldDeriv 0
  refine ⟨toMero 0 (fun z => eval z (intPoly P₀)) + ∑ p ∈ S, ∑ j ∈ Icc 2 (m p),
    toMero 0 (fun _ => -cf p j / (j - 1 : ℕ)) / toMero 0 (fun z => z - p) ^ (j - 1),
    (ratSubfield 0).add_mem (poly_mem_ratSubfield 0 _) ((ratSubfield 0).sum_mem fun p _ =>
      (ratSubfield 0).sum_mem fun _ _ => (ratSubfield 0).div_mem (const_mem_ratSubfield 0 _)
        ((ratSubfield 0).pow_mem (by
          rw [toMero_sub (g := fun z => z) analyticAt_id analyticAt_const]
          exact (ratSubfield 0).sub_mem (id_mem_ratSubfield 0) (const_mem_ratSubfield 0 p)) _)),
    ?_⟩
  rw [hD.1, meroDeriv_poly, derivative_intPoly, hD.map_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun p _ => ?_)
  rw [hD.map_sum]; refine sum_congr rfl fun j hj => ?_
  have hj2 := (mem_Icc.mp hj).1
  have hzp : toMero 0 (fun z => z - p) ≠ 0 := by
    simpa using toMero_poly_ne_zero 0 (X_sub_C_ne_zero p)
  have hdz : meroDeriv 0 (toMero 0 fun z => z - p) = 1 := by
    exact (meroDeriv_toMero_of_hasDerivAt (analyticAt_id.fun_sub analyticAt_const)
      (Eventually.of_forall fun z => by simpa using (hasDerivAt_id z).sub_const p)).trans
      (toMero_one 0)
  rw [hD.map_div, (meroDeriv_eq_zero_iff 0 _).mpr ⟨_, rfl⟩, zero_mul, zero_sub, hD.map_pow, hdz,
    mul_one, toMero_natCast, ← mul_assoc, ← toMero_mul analyticAt_const analyticAt_const, ← pow_mul,
    show toMero 0 (fun _ => -cf p j / (j - 1 : ℕ) * (j - 1 : ℕ)) = -toMero 0 fun _ => cf p j by
      rw [← toMero_neg analyticAt_const]; congr 1; ext
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
    neg_mul, neg_neg, show toMero 0 (fun z => z - p) ^ ((j - 1) * 2) =
      toMero 0 (fun z => z - p) ^ (j - 2) * toMero 0 (fun z => z - p) ^ j by
        rw [← pow_add]; exact congrArg (_ ^ ·) (by omega),
    show j - 1 - 1 = j - 2 by omega, mul_comm (toMero 0 _),
    mul_div_mul_left _ _ (pow_ne_zero _ hzp)]

/-- Realization of sharp thresholds `n = 3, 4, 5` for autonomous rational vector fields. -/
theorem autonomous_rational_thresholds_three_four_five :
    (∀ P Q : ℂ[X], IsCoprime P Q → eval (0 : ℂ) Q ≠ 0 → eval (0 : ℂ) P ≠ 0 →
      (∃ q : ℂ, eval q Q = 0 ∧ eval q (derivative Q) ≠ 0) →
      ∀ φ : ℕ → ℂ → ℂ, IsPicardSeq (fun p => eval p.2 P / eval p.2 Q) φ →
        (∀ k < 3, IsElementaryAt (φ k) 0) ∧ ¬ IsLiouvilleElementary (φ 3) ∧
        (∀ m : ℕ, 3 ≤ m → ¬ IsLiouvilleAt (φ m) 0 ∧ ¬ IsElementaryAt (φ m) 0)) ∧
    (∀ (c q : ℂ) (m : ℕ), c ≠ 0 → q ≠ 0 → 2 ≤ m →
      ∀ φ : ℕ → ℂ → ℂ, IsPicardSeq (fun p => c / (p.2 - q) ^ m) φ →
        toMero 0 (φ 2) ∈ ratSubfield 0 ∧ (∀ k < 4, IsElementaryAt (φ k) 0) ∧
        ¬ IsLiouvilleElementary (φ 4) ∧
        (∀ k : ℕ, 4 ≤ k → ¬ IsLiouvilleAt (φ k) 0 ∧ ¬ IsElementaryAt (φ k) 0)) ∧
    (let f₅ : ℂ → ℂ := fun y =>
        (189 : ℂ) / 4394 - 10092 / (2197 * (1 - y) ^ 2) + 24389 / (4394 * (1 - y) ^ 3);
      f₅ 0 = 1 ∧
      ∀ φ : ℕ → ℂ → ℂ, IsPicardSeq (fun p => f₅ p.2) φ →
        (∀ k ≤ 3, toMero 0 (φ k) ∈ ratSubfield 0) ∧ (∀ k < 5, IsElementaryAt (φ k) 0) ∧
        ¬ IsLiouvilleElementary (φ 5) ∧
        (∀ m : ℕ, 5 ≤ m → ¬ IsLiouvilleAt (φ m) 0 ∧ ¬ IsElementaryAt (φ m) 0)) := by
  have hrat0 {g : ℂ → ℂ} (A B : ℂ[X]) (hB0 : eval (0 : ℂ) B ≠ 0)
      (he : g =ᶠ[𝓝 0] fun t => eval t A / eval t B) : toMero 0 g ∈ ratSubfield 0 := by
    rw [toMero_congr he, toMero_div (poly_analyticAt A 0) (poly_analyticAt B 0) hB0]
    exact (ratSubfield 0).div_mem (poly_mem_ratSubfield 0 A) (poly_mem_ratSubfield 0 B)
  have hratA (A B : ℂ[X]) (hB0 : eval (0 : ℂ) B ≠ 0) :
      AnalyticAt ℂ (fun p : ℂ × ℂ => eval p.2 A / eval p.2 B) (0, 0) := by
    exact AnalyticAt.comp (g := fun y => eval y A / eval y B) (f := Prod.snd) (x := (0, 0))
      ((poly_analyticAt A 0).fun_div (poly_analyticAt B 0) hB0) analyticAt_snd
  refine ⟨fun P Q hcop hQ0 hP0 ⟨q, hqQ, hqdQ⟩ φ hφ => ?_, fun c q m hc hq hm φ hφ => ?_, ?_⟩
  · let v := eval (0 : ℂ) P / eval (0 : ℂ) Q; have hv : v ≠ 0 := div_ne_zero hP0 hQ0
    have hφ1 : φ 1 =ᶠ[𝓝 0] fun t => v * t := eventuallyEq_of_hasDerivAt_eq
      ((hφ.2 0).1.trans (by simp)) (hφ.2 0).2
      (hφ.1.mono fun t ht => by simpa [v, ht] using (hasDerivAt_id t).const_mul v)
    let Pv := P.comp (C v * X); let Qv := Q.comp (C v * X)
    have hQv0 : eval (0 : ℂ) Qv ≠ 0 := by simpa [Qv, eval_comp] using hQ0
    have hQv : Qv ≠ 0 := fun h => hQv0 (by simp [h])
    have h2nr : toMero 0 (φ 2) ∉ ratSubfield 0 := fun h2r => by
      have hfa := hratA P Q hQ0
      obtain ⟨P₀, cf, -, hmero, hpr⟩ := partial_fractions_complex Pv Qv hQv
      have hp : q / v ∈ Qv.roots.toFinset := Multiset.mem_toFinset.mpr
        ((mem_roots hQv).mpr (by simp [Qv, eval_comp, mul_div_cancel₀ q hv, hqQ]))
      have hm1 : Qv.rootMultiplicity (q / v) = 1 := by
        have h1 := (rootMultiplicity_pos hQv).mpr
          ((mem_roots hQv).mp (Multiset.mem_toFinset.mp hp))
        by_contra h
        obtain ⟨U, hU⟩ := (le_rootMultiplicity_iff hQv).mp
          (show 2 ≤ Qv.rootMultiplicity (q / v) by omega)
        have hd := congrArg (eval (q / v) ∘ derivative) hU
        simp only [Qv, Function.comp_apply, derivative_mul, derivative_comp, derivative_pow,
          derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_add, eval_mul,
          eval_comp, eval_pow, eval_sub, eval_X, eval_C, mul_div_cancel₀ q hv] at hd
        exact hqdQ (by simpa [hv] using hd)
      obtain ⟨r', hr', hr'e⟩ := hiPoles P₀ Qv.roots.toFinset Qv.rootMultiplicity cf
      refine rat_no_deriv_of_nonzero_res 0 Qv.roots.toFinset (cf · 1) hp
        (hm1 ▸ (hpr _ hp).1 (let ⟨u, w, e⟩ := hcop; ⟨u.comp (C v * X), w.comp (C v * X), by
          rw [← one_comp (p := C v * X), ← e]; simp only [Pv, Qv, add_comp, mul_comp]⟩))
        ⟨toMero 0 (φ 2) - r', (ratSubfield 0).sub_mem h2r hr', ?_⟩
      have hd2 : ∀ᶠ z in 𝓝 0, HasDerivAt (φ 2) (eval z Pv / eval z Qv) z := by
        filter_upwards [(hφ.2 1).2, hφ1] with z h1 h2; simpa [Pv, Qv, eval_comp, h2] using h1
      rw [(meroDeriv_isFieldDeriv 0).map_sub,
        meroDeriv_toMero_of_hasDerivAt (picardSeq_analyticAt hfa hφ 2).1 hd2,
        show toMero 0 (fun z => eval z Pv / eval z Qv) = _ from
          toMero_div (poly_analyticAt Pv 0) (poly_analyticAt Qv 0) hQv0,
        hmero 0, hr'e, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p hp' => by
        have := (rootMultiplicity_pos hQv).mpr ((mem_roots hQv).mp (Multiset.mem_toFinset.mp hp'))
        rw [show Finset.Icc 1 (Qv.rootMultiplicity p) = insert 1 (Finset.Icc 2 (Qv.rootMultiplicity
          p))
          by ext; simp; omega, Finset.sum_insert (by simp), pow_one, add_sub_cancel_right]
    obtain ⟨k₀, _, hmin, -, hpre, hnLE, hpost⟩ :=
      (autonomous_rational_log_barrier P Q hcop hQ0 hφ).2.2.2.2 ⟨2, h2nr⟩
    obtain rfl : k₀ = 2 := by by_contra h; exact h2nr (hmin 2 (by omega))
    exact ⟨fun k hk => hpre k (by omega), hnLE, hpost⟩
  · let P : ℂ[X] := C c; let Q : ℂ[X] := (X - C q) ^ m
    have hnq : (-q) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr hq)
    have hQ0 : eval (0 : ℂ) Q ≠ 0 := by simpa [Q] using hnq
    have hcop : IsCoprime P Q := ⟨C c⁻¹, 0, by simp [P, ← C_mul, inv_mul_cancel₀ hc]⟩
    have hφ' : IsPicardSeq (fun p => eval p.2 P / eval p.2 Q) φ := by simpa [P, Q] using hφ
    let r := m - 1; have hr1 : 1 ≤ r := by omega
    have hrc : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let v : ℂ := c / (-q) ^ m; have hv : v ≠ 0 := div_ne_zero hc hnq
    have hφ1 : φ 1 =ᶠ[𝓝 0] fun t => v * t := eventuallyEq_of_hasDerivAt_eq
      ((hφ.2 0).1.trans (by simp)) (hφ.2 0).2
      (hφ.1.mono fun t ht => by simpa [v, ht] using (hasDerivAt_id t).const_mul v)
    let g₂ (t : ℂ) : ℂ := -q / r * (1 - ((1 - v / q * t) ^ r)⁻¹)
    have h1ne : ∀ᶠ t in 𝓝 (0 : ℂ), 1 - v / q * t ≠ 0 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne (by
        simp)
    have hφ2 : φ 2 =ᶠ[𝓝 0] g₂ := eventuallyEq_of_hasDerivAt_eq
      ((hφ.2 1).1.trans (by dsimp only [g₂]; simp only [mul_zero, sub_zero, one_pow, inv_one,
        sub_self])) (hφ.2 1).2 <| by
        filter_upwards [hφ1, h1ne] with t ht hxt
        refine (((hasDerivAt_const t (1 : ℂ)).sub ((((hasDerivAt_const t (1 : ℂ)).sub
          ((hasDerivAt_id t).const_mul (v / q))).pow r).inv (pow_ne_zero r hxt))).const_mul
          (-q / r)).congr_deriv ?_
        dsimp only [Pi.pow_apply, Pi.sub_apply, id]
        rw [← pow_mul, show (1 - v / q * t) ^ (r * 2) = (1 - v / q * t) ^ (r - 1) *
          (1 - v / q * t) ^ m by rw [← pow_add]; exact congrArg (_ ^ ·) (by omega), ht,
          show v * t - q = -q * (1 - v / q * t) by field_simp [hq]; ring, mul_pow]
        simp only [zero_sub, mul_one, mul_neg, neg_neg, v]
        set z : ℂ := 1 - v / q * t
        have hp1 : z ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) hxt
        have hp2 : z ^ m ≠ 0 := pow_ne_zero m hxt
        field_simp [hrc, hq, hnq, hp1, hp2]
    have hφ2r : toMero 0 (φ 2) ∈ ratSubfield 0 :=
      hrat0 (C (-q) * ((1 - C (v / q) * X) ^ r - 1)) (C (r : ℂ) * (1 - C (v / q) * X) ^ r)
        (by simp [hrc]) (hφ2.trans (h1ne.mono fun t hxt => by
          dsimp only [g₂]
          simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_one, eval_X]
          set z : ℂ := 1 - v / q * t
          change -q / r * (1 - (z ^ r)⁻¹) = -q * (z ^ r - 1) / (r * z ^ r)
          have h1 : z ^ r ≠ 0 := pow_ne_zero r hxt; field_simp [hrc, h1]))
    have h3nr : toMero 0 (φ 3) ∉ ratSubfield 0 := fun h3r => by
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ r - C (m : ℂ))
        (by rw [degree_X_pow_sub_C (by omega)]; exact ne_of_gt (by exact_mod_cast hr1))
      have hαr : α ^ r = m := sub_eq_zero.mp (by simpa [IsRoot] using hα)
      have hα0 : α ≠ 0 := fun h => by
        rw [h, zero_pow (by omega : r ≠ 0)] at hαr
        exact Nat.cast_ne_zero.mpr (by omega : m ≠ 0) hαr.symm
      let y (t : ℂ) := α * (1 - v / q * t); let γ := -(α * v / q)
      have hγ : γ ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hα0 hv) hq)
      have hyc : Continuous y :=
        continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
      have hyr0 : y 0 ^ r ≠ 1 := by
        simpa only [y, mul_zero, sub_zero, mul_one, hαr] using
          (Nat.cast_ne_one (R := ℂ)).mpr (by omega)
      let β : ℂ := c * (-(r : ℂ) / q) ^ m * (α ^ (m * r))⁻¹
      have hβ : β ≠ 0 := mul_ne_zero (mul_ne_zero hc (pow_ne_zero m
        (div_ne_zero (neg_ne_zero.mpr hrc) hq))) (inv_ne_zero (pow_ne_zero _ hα0))
      obtain ⟨As, cs, hcs, hSd⟩ := cycDecomp hr1 hm (Or.inr rfl)
      let Yp : ℂ[X] := C α * (1 - C (v / q) * X); let Dp : ℂ[X] := (Yp ^ r - 1) ^ r
      let Np : ℂ[X] := C (β / γ) * (Yp * As.comp (Yp ^ r - 1) + Yp * Dp)
      have hDp0 : eval (0 : ℂ) Dp ≠ 0 := by
        simp only [Dp, eval_pow, eval_sub, eval_one]
        exact pow_ne_zero r (sub_ne_zero.mpr (by simpa [Yp, y] using hyr0))
      let Sfn (t : ℂ) := eval t Np / eval t Dp
      have hSan : AnalyticAt ℂ Sfn 0 := (poly_analyticAt Np 0).div (poly_analyticAt Dp 0) hDp0
      have hdd : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (fun x => φ 3 x - Sfn x)
          (β * cs * (r / (y t ^ r - 1))) t := by
        filter_upwards [(hφ.2 2).2, hφ2, ((continuous_pow r).comp hyc).continuousAt.eventually_ne
          hyr0, h1ne] with t hd3 h2t hyrt hxt
        have hdy : HasDerivAt y γ t := (((hasDerivAt_const t (1 : ℂ)).sub
          ((hasDerivAt_id t).const_mul (v / q))).const_mul α).congr_deriv (by dsimp [γ]; ring)
        have hdS := (((hSd (y t) hyrt).comp t hdy).const_mul (β / γ)).congr_of_eventuallyEq
          (((continuous_pow r).comp hyc).continuousAt.eventually_ne hyrt |>.mono fun x hx => by
            have hYp : eval x Yp = y x := by simp [Yp, y]
            have hm1r : m - 1 = r := by omega
            change Sfn x = _
            simp only [Function.comp_apply, if_true, Sfn, Np, Dp, hm1r, eval_mul, eval_C,
              eval_add, eval_comp, eval_pow, eval_sub, eval_one, hYp]
            rw [mul_div_assoc]; congr 1
            have hyx : y x ^ r ≠ 1 := hx
            rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero r (sub_ne_zero.mpr hyx))])
        refine (hd3.fun_sub hdS).congr_deriv ?_
        have h1r : (1 : ℂ) + r = m := by exact_mod_cast (show 1 + r = m by omega)
        have hgq : g₂ t - q = -q / (r * (1 - v / q * t) ^ r) * (y t ^ r - 1) := by
          set z : ℂ := 1 - v / q * t
          have h1 : z ^ r ≠ 0 := pow_ne_zero r hxt
          change -q / r * (1 - (z ^ r)⁻¹) - q = -q / (r * z ^ r) * ((α * z) ^ r - 1)
          rw [mul_pow, hαr, ← h1r]; field_simp [hrc, h1]; ring
        have hqr : (-(r : ℂ) / q) ^ m * (-q / r) ^ m = 1 := by
          rw [← mul_pow, show (-(r : ℂ) / q) * (-q / r) = 1 by field_simp [hq, hrc], one_pow]
        have hfg : c / (g₂ t - q) ^ m = β * (y t ^ (m * r) / (y t ^ r - 1) ^ m) := by
          rw [hgq, mul_pow, show (-q / ((r : ℂ) * (1 - v / q * t) ^ r)) ^ m =
            (-q / r) ^ m / ((1 - v / q * t) ^ r) ^ m by rw [← div_div, div_pow]]
          have h1 : (-q / (r : ℂ)) ^ m ≠ 0 :=
            pow_ne_zero m (div_ne_zero (neg_ne_zero.mpr hq) hrc)
          have h2 : α ^ (m * r) ≠ 0 := pow_ne_zero (m * r) hα0
          have h3 : ((1 - v / q * t) ^ r) ^ m ≠ 0 := pow_ne_zero m (pow_ne_zero r hxt)
          have h4 : (y t ^ r - 1) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hyrt)
          have hyrm : y t ^ (m * r) = α ^ (m * r) * ((1 - v / q * t) ^ r) ^ m := by
            dsimp only [y]; rw [mul_pow, ← pow_mul, mul_comm r m]
          rw [hyrm]; dsimp only [β]
          rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero (div_ne_zero h1 h3) h4) h4,
            mul_assoc (c * _), mul_left_comm ((α ^ (m * r))⁻¹),
            ← mul_assoc (α ^ (m * r)), mul_inv_cancel₀ h2, one_mul]
          rw [show c * (-(r : ℂ) / q) ^ m * ((1 - v / q * t) ^ r) ^ m *
            ((-q / r) ^ m / ((1 - v / q * t) ^ r) ^ m * (y t ^ r - 1) ^ m) =
            c * ((-(r : ℂ) / q) ^ m * (-q / r) ^ m) * (y t ^ r - 1) ^ m *
            (((1 - v / q * t) ^ r) ^ m / ((1 - v / q * t) ^ r) ^ m) by ring,
            div_self h3, mul_one, hqr, mul_one]
        rw [h2t, hfg]; field_simp [hγ]; ring
      obtain ⟨hup, hui, huf⟩ := rtUProps hr1
      let tl (l : ℕ) := q / v * (1 - rtU r ^ l / α)
      have hyt (l : ℕ) (t : ℂ) : y t - rtU r ^ l = γ * (t - tl l) := by
        dsimp [y, γ, tl]; field_simp [hq, hv, hα0]; ring
      have hti {a b : ℕ} (ha : a < r) (hb : b < r) (e : tl a = tl b) : a = b := hui a ha b hb <|
        mul_right_cancel₀ (inv_ne_zero hα0)
          (by linear_combination -mul_left_cancel₀ (div_ne_zero hq hv) e)
      have ht0 {l : ℕ} (hl : l < r) : tl l ≠ 0 := fun h0 => hyr0 <| by
        have h := hyt l 0; rw [h0, sub_self, mul_zero, sub_eq_zero] at h; rw [h, hup l]
      classical
      let κ := β * cs * γ⁻¹
      refine rat_no_deriv_of_nonzero_res 0 ((Finset.range r).image tl)
        (fun p => if h : ∃ l < r, tl l = p then κ * rtU r ^ h.choose else 0)
        (p₀ := tl 0) (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr1, rfl⟩)
        (by have hx : ∃ l < r, tl l = tl 0 := ⟨0, hr1, rfl⟩
            rw [dif_pos hx]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hβ
              (Complex.ofReal_ne_zero.mpr hcs.ne')) (inv_ne_zero hγ)) (pow_ne_zero _ (exp_ne_zero
                _)))
        ⟨toMero 0 (φ 3) - toMero 0 Sfn, (ratSubfield 0).sub_mem h3r (hrat0 Np Dp hDp0 .rfl), ?_⟩
      have ha3 := (picardSeq_analyticAt (hratA P Q hQ0) hφ' 3).1
      have han (l : ℕ) (hl : l ∈ Finset.range r) :
          AnalyticAt ℂ (fun t => κ * rtU r ^ l / (t - tl l)) 0 :=
        analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const)
          (sub_ne_zero.mpr (ht0 (Finset.mem_range.mp hl)).symm)
      rw [← toMero_sub ha3 hSan, meroDeriv_toMero_of_hasDerivAt (ha3.fun_sub hSan) hdd,
        toMero_congr (h := fun t => ∑ l ∈ Finset.range r, κ * rtU r ^ l / (t - tl l))
          (((continuous_pow r).comp hyc).continuousAt.eventually_ne hyr0 |>.mono fun t hyrt => by
            rw [huf (y t) hyrt, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
            rw [hyt l t]; dsimp [κ]; field_simp [hγ]),
        toMero_sum _ _ _ han, Finset.sum_image fun a ha b hb =>
          hti (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlr := Finset.mem_range.mp hl; have hx : ∃ k < r, tl k = tl l := ⟨l, hlr, rfl⟩
      rw [dif_pos hx, hti hx.choose_spec.1 hlr hx.choose_spec.2]
      exact toMero_div analyticAt_const
        (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr (ht0 hlr).symm)
    obtain ⟨k₀, _, hmin, hknr, hpre, hnLE, hpost⟩ :=
      (autonomous_rational_log_barrier P Q hcop hQ0 hφ').2.2.2.2 ⟨3, h3nr⟩
    obtain rfl : k₀ = 3 := by
      by_contra; rcases (show k₀ = 2 ∨ 3 < k₀ by omega) with rfl | h
      · exact hknr hφ2r
      · exact h3nr (hmin 3 h)
    exact ⟨hφ2r, fun k hk => hpre k (by omega), hnLE, hpost⟩
  · intro f₅; refine ⟨by dsimp [f₅]; norm_num, fun φ hφ => ?_⟩
    let P₅ : ℂ[X] := 189 * (1 - X) ^ 3 - 20184 * (1 - X) + 24389
    let Q₅ : ℂ[X] := 4394 * (1 - X) ^ 3
    have hQ₅0 : eval (0 : ℂ) Q₅ ≠ 0 := by simp [Q₅]
    have hcop₅ : IsCoprime P₅ Q₅ := by
      obtain ⟨u, w, e⟩ := (((irreducible_X_sub_C (1 : ℂ)).coprime_iff_not_dvd.mpr
        fun ⟨u, (hu : P₅ = _)⟩ => by
        have h1 : eval (1 : ℂ) P₅ = 24389 := by
          simp only [P₅, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_ofNat]
          norm_num
        have h0 : eval (1 : ℂ) P₅ = 0 := by
          rw [hu, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
        exact (by norm_num : (24389 : ℂ) ≠ 0) (h1.symm.trans h0)).symm).pow_right (n := 3)
      refine ⟨u, C (-4394 : ℂ)⁻¹ * w, ?_⟩
      rw [show Q₅ = C (-4394) * (X - C 1) ^ 3 by simp only [Q₅, map_neg, map_ofNat, map_one]; ring,
        mul_assoc, mul_left_comm w, ← mul_assoc (C _), ← C_mul, inv_mul_cancel₀ (by norm_num)];
          simpa using e
    have hf₅ (y : ℂ) (hy : y ≠ 1) : f₅ y = eval y P₅ / eval y Q₅ := by
      simp only [f₅, P₅, Q₅, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_ofNat]
      field_simp [sub_ne_zero.mpr hy.symm]; ring
    have hfa₅ := hratA P₅ Q₅ hQ₅0
    have hφ' : IsPicardSeq (fun p => eval p.2 P₅ / eval p.2 Q₅) φ := ⟨hφ.1, fun k => ⟨(hφ.2 k).1, by
      obtain ⟨ha, h0⟩ := picardSeq_analyticAt (hfa₅.congr (continuous_snd.continuousAt.eventually_ne
        (by norm_num) |>.mono fun p hp => (hf₅ p.2 hp).symm)) hφ k
      filter_upwards [(hφ.2 k).2, ha.continuousAt.eventually_ne
        (show φ k 0 ≠ 1 by rw [h0]; exact zero_ne_one)] with t hd hne
      exact hd.congr_deriv (hf₅ (φ k t) hne)⟩⟩
    have hφ1 : φ 1 =ᶠ[𝓝 0] id := eventuallyEq_of_hasDerivAt_eq (hφ.2 0).1 (hφ.2 0).2
      (hφ.1.mono fun t ht => (hasDerivAt_id t).congr_deriv (by rw [ht]; dsimp [f₅]; norm_num))
    let g₂ (t : ℂ) : ℂ := 1 - (1 + 3 / 26 * t) ^ 2 * (1 - 42 / 13 * t) / (1 - t) ^ 2
    have hφ2 : φ 2 =ᶠ[𝓝 0] g₂ := eventuallyEq_of_hasDerivAt_eq
      ((hφ.2 1).1.trans (by simp [g₂])) (hφ.2 1).2 <| by
        filter_upwards [hφ1, eventually_ne_nhds one_ne_zero.symm] with t ht hne
        have h1t := sub_ne_zero.mpr hne.symm
        exact ((hasDerivAt_const t (1 : ℂ)).sub (((((hasDerivAt_const t (1 : ℂ)).add
          ((hasDerivAt_id t).const_mul (3 / 26))).pow 2).mul ((hasDerivAt_const t (1 : ℂ)).sub
          ((hasDerivAt_id t).const_mul (42 / 13)))).div (((hasDerivAt_const t (1 : ℂ)).sub
          (hasDerivAt_id t)).pow 2) (pow_ne_zero 2 h1t))).congr_deriv
          (by dsimp [id] at ht ⊢; rw [ht]; dsimp [f₅]; field_simp [h1t]; ring)
    have hφ2r : toMero 0 (φ 2) ∈ ratSubfield 0 :=
      hrat0 ((1 - X) ^ 2 - (1 + C (3 / 26) * X) ^ 2 * (1 - C (42 / 13) * X)) ((1 - X) ^ 2)
        (by simp) (hφ2.trans (eventually_ne_nhds one_ne_zero.symm |>.mono fun t hne => by
          have h1t := pow_ne_zero 2 (sub_ne_zero.mpr hne.symm)
          simp only [g₂, eval_sub, eval_mul, eval_pow, eval_add, eval_one, eval_C, eval_X]
          field_simp [h1t]))
    let ι := Int.castRingHom ℂ; let Dpz : ℤ[X] := (1 + 3 * X) ^ 5 * (1 - 84 * X) ^ 2
    let Q₀z : ℤ[X] := 25 * X - 1290 * X ^ 2 + 6710 * X ^ 3 - 2106835 * X ^ 4 +
      29099859 * X ^ 5 - 156944552 * X ^ 6 - 195668816 * X ^ 7
    let Q₀c := Q₀z.map ι; let Dpc := Dpz.map ι; let sX : ℂ[X] := C 26⁻¹ * X
    have hD0 : eval (0 : ℂ) Dpc ≠ 0 := by simp [Dpc, Dpz]
    let g₃ (t : ℂ) : ℂ := 189 / 4394 * t + 841 / 845 * (eval (t / 26) Q₀c / eval (t / 26) Dpc)
    have hφ3 : φ 3 =ᶠ[𝓝 0] g₃ := eventuallyEq_of_hasDerivAt_eq
      ((hφ.2 2).1.trans (by dsimp [g₃, Q₀c, Q₀z, Dpc, Dpz]; norm_num)) (hφ.2 2).2 <| by
        filter_upwards [hφ2, eventually_ne_nhds one_ne_zero.symm,
          eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ -26 / 3),
          eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ 13 / 42)] with t ht h1 h2 h3
        set u := t / 26; have htu : t = 26 * u := by dsimp [u]; ring
        have hu1 : 1 + 3 * u ≠ 0 := fun h => h2 (by rw [htu]; linear_combination 26 / 3 * h)
        have hu2 : 1 - 84 * u ≠ 0 := fun h => h3 (by rw [htu]; linear_combination -13 / 42 * h)
        have h1u : 1 - 26 * u ≠ 0 := htu ▸ sub_ne_zero.mpr h1.symm
        have hdu : HasDerivAt (· / (26 : ℂ)) 26⁻¹ t := by simpa using (hasDerivAt_id t).div_const 26
        refine (((hasDerivAt_id t).const_mul (189 / 4394)).add
          ((((Q₀c.hasDerivAt u).comp t hdu).fun_div ((Dpc.hasDerivAt u).comp t hdu)
            (by simpa [Dpc, Dpz] using mul_ne_zero (pow_ne_zero 5 hu1) (pow_ne_zero 2 hu2))
            ).const_mul (841 / 845))).congr_deriv ?_
        rw [ht]; dsimp only [f₅]
        have hg1 : 1 - g₂ t = (1 + 3 * u) ^ 2 * (1 - 84 * u) / (1 - 26 * u) ^ 2 := by
          simp only [g₂, htu]; field_simp [h1u]; ring
        have hDe : eval u Dpc = (1 + 3 * u) ^ 5 * (1 - 84 * u) ^ 2 := by simp [Dpc, Dpz]
        have hdDe : eval u (derivative Dpc) =
            (1 + 3 * u) ^ 4 * (1 - 84 * u) * (-153 - 1764 * u) := by
          simp only [Dpc, Dpz, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
            Polynomial.map_sub, Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_X,
            derivative_mul, derivative_pow, derivative_add, derivative_sub, derivative_one,
            derivative_ofNat, derivative_X, C_eq_natCast, eval_mul, eval_pow, eval_add, eval_sub,
            eval_natCast, eval_ofNat, eval_one, eval_zero, eval_X]; ring
        have hQe : eval u Q₀c = 25 * u - 1290 * u ^ 2 + 6710 * u ^ 3 - 2106835 * u ^ 4 +
            29099859 * u ^ 5 - 156944552 * u ^ 6 - 195668816 * u ^ 7 := by simp [Q₀c, Q₀z]
        have hdQe : eval u (derivative Q₀c) = 25 - 2580 * u + 20130 * u ^ 2 - 8427340 * u ^ 3 +
            145499295 * u ^ 4 - 941667312 * u ^ 5 - 1369681712 * u ^ 6 := by
          simp only [Q₀c, Q₀z, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_X, derivative_sub,
            derivative_add, derivative_mul, derivative_pow, derivative_ofNat, derivative_X,
            C_eq_natCast, eval_sub, eval_add, eval_mul, eval_pow, eval_natCast, eval_ofNat,
            eval_one, eval_zero, eval_X]; ring
        change 189 / 4394 * 1 + 841 / 845 * ((eval u (derivative Q₀c) * 26⁻¹ * eval u Dpc -
          eval u Q₀c * (eval u (derivative Dpc) * 26⁻¹)) / eval u Dpc ^ 2) = _
        rw [hg1, hDe, hdDe, hQe, hdQe]
        set a : ℂ := 1 + 3 * u; set b : ℂ := 1 - 84 * u; set w : ℂ := 1 - 26 * u
        have ha : a ≠ 0 := hu1; have hb : b ≠ 0 := hu2; have hw : w ≠ 0 := h1u
        field_simp [ha, hb, hw]; dsimp only [a, b, w]; ring
    have hφ3r : toMero 0 (φ 3) ∈ ratSubfield 0 := by
      let B₃ := C (4394 * 845) * Dpc.comp sX
      have hB₃0 : eval (0 : ℂ) B₃ ≠ 0 := by simp [B₃, sX, eval_comp, hD0]
      refine hrat0 (C (189 * 845) * X * Dpc.comp sX + C (841 * 4394) * Q₀c.comp sX) B₃ hB₃0
        (hφ3.trans ((poly_analyticAt B₃ 0).continuousAt.eventually_ne hB₃0 |>.mono fun t ht => ?_))
      have hDt : eval (t / 26) Dpc ≠ 0 := fun h =>
        ht (by simp [B₃, sX, eval_comp, ← div_eq_inv_mul, h])
      simp only [B₃, sX, g₃, eval_add, eval_mul, eval_C, eval_X, eval_comp, ← div_eq_inv_mul]
      field_simp [hDt]
    have h4nr : toMero 0 (φ 4) ∉ ratSubfield 0 := fun h4r => by
      let Epz : ℤ[X] := (845 - 945 * X) * Dpz - 841 * Q₀z
      let Ec := Epz.map ι; let Rc := (-24 * Dpz ^ 2 * Epz + 24505 * Dpz ^ 3).map ι
      have hEc0 : eval (0 : ℂ) Ec ≠ 0 := by simp [Ec, Epz, Dpz, Q₀z]
      have hEcn : Ec ≠ 0 := fun h => hEc0 (by simp [h])
      have hlinr : toMero 0 (fun z => (189 : ℂ) / 4394 * z) ∈ ratSubfield 0 := by
        rw [toMero_mul (h := fun z => z) analyticAt_const analyticAt_id]
        exact (ratSubfield 0).mul_mem (const_mem_ratSubfield 0 _) (id_mem_ratSubfield 0)
      obtain ⟨A₄, B₄, hB₄, -, h4e⟩ := rat_coprime_repr 0 ((ratSubfield 0).sub_mem h4r hlinr)
      let κ : ℂ := 841 * 845 ^ 2 / 4394; have hκ : κ ≠ 0 := by norm_num
      have hsc (Z : ℂ[X]) : (Z.comp sX).comp (C 26 * X) = Z := by
        simp [sX, comp_assoc, mul_comp, ← mul_assoc, ← C_mul]
      let A₄s := C (26 * κ)⁻¹ * A₄.comp (C 26 * X); let B₄s := B₄.comp (C 26 * X)
      have hB₄s : B₄s ≠ 0 := fun h => hB₄
        (by simpa [B₄s, sX, comp_assoc, mul_comp, ← mul_assoc,
          ← C_mul] using congrArg (·.comp sX) h)
      refine f5NoRat ⟨polyMeroHom 0 A₄s / polyMeroHom 0 B₄s, (ratSubfield 0).div_mem
        (poly_mem_ratSubfield 0 _) (poly_mem_ratSubfield 0 _), ?_⟩
      have hd4 : (derivative A₄ * B₄ - A₄ * derivative B₄) * Ec.comp sX ^ 3 =
          C κ * Rc.comp sX * B₄ ^ 2 := by
        have hlin : meroDeriv 0 (toMero 0 fun z => (189 : ℂ) / 4394 * z) =
            toMero 0 fun _ => (189 : ℂ) / 4394 :=
          meroDeriv_toMero_of_hasDerivAt (analyticAt_const.fun_mul analyticAt_id)
            (Eventually.of_forall fun z => by simpa using (hasDerivAt_id z).const_mul _)
        rw [← poly_div_eq_iff 0 (pow_ne_zero 2 hB₄) (pow_ne_zero 3 fun h =>
            hEcn (by
              have hc := congrArg (·.comp (C 26 * X)) h
              rwa [hsc, zero_comp] at hc)),
          ← rat_deriv_poly_div, ← h4e, (meroDeriv_isFieldDeriv 0).map_sub,
          show meroDeriv 0 (toMero 0 (φ 4)) - meroDeriv 0 (toMero 0 fun z => (189 : ℂ) / 4394 * z) =
            toMero 0 (fun z => eval (φ 3 z) P₅ / eval (φ 3 z) Q₅) -
            toMero 0 (fun _ => (189 : ℂ) / 4394) from congrArg₂ (· - ·)
              (meroDeriv_toMero_of_hasDerivAt (picardSeq_analyticAt hfa₅ hφ' 4).1 (hφ'.2 3).2)
              hlin]
        obtain ⟨ha3, h03⟩ := picardSeq_analyticAt hfa₅ hφ' 3
        have hfg3 : AnalyticAt ℂ (fun z => eval (φ 3 z) P₅ / eval (φ 3 z) Q₅) 0 :=
          (AnalyticAt.comp_of_eq (g := fun y => eval y P₅) (poly_analyticAt P₅ 0) ha3 h03).fun_div
            (AnalyticAt.comp_of_eq (g := fun y => eval y Q₅) (poly_analyticAt Q₅ 0) ha3 h03)
            (by simpa [h03] using hQ₅0)
        change _ = toMero 0 (fun z => eval z (C κ * Rc.comp sX)) /
          toMero 0 (fun z => eval z (Ec.comp sX ^ 3))
        rw [← toMero_sub hfg3 analyticAt_const,
          ← toMero_div (poly_analyticAt _ 0) (poly_analyticAt _ 0)
            (by rw [eval_pow]; exact pow_ne_zero 3 (by simpa [sX, eval_comp] using hEc0))]
        refine toMero_congr ?_
        filter_upwards [hφ3, (poly_analyticAt (Dpc.comp sX) 0).continuousAt.eventually_ne
          (by simpa [sX, eval_comp] using hD0),
          (poly_analyticAt (Ec.comp sX) 0).continuousAt.eventually_ne
            (by simpa [sX, eval_comp] using hEc0)] with t ht hDt hEt
        set u := t / 26
        simp only [sX, eval_comp, eval_mul, eval_C, eval_X, show (26 : ℂ)⁻¹ * t = u by ring,
          eval_pow] at hDt hEt ⊢
        have h1g : 1 - g₃ t = eval u Ec / (845 * eval u Dpc) := by
          have hDu : eval u Dpc ≠ 0 := hDt
          dsimp only [g₃]; rw [show t / 26 = u from rfl, show t = 26 * u by dsimp [u]; ring]
          simp only [Ec, Epz, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat,
            Polynomial.map_X, eval_sub, eval_mul, eval_ofNat, eval_X]
          change _ = _ / (845 * eval u Dpc); field_simp [hDu]; ring
        rw [ht, ← hf₅ _ fun h : g₃ t = 1 => hEt ((div_eq_zero_iff.mp
          (h1g.symm.trans (sub_eq_zero.mpr h.symm))).resolve_right
          (mul_ne_zero (by norm_num) hDt))]; dsimp only [f₅, κ]; rw [h1g]
        have hDu : eval u Dpc ≠ 0 := hDt; have hEu : eval u Ec ≠ 0 := hEt
        rw [show eval u Rc = -24 * eval u Dpc ^ 2 * eval u Ec + 24505 * eval u Dpc ^ 3 by
          simp [Rc, Ec, Dpc]]
        field_simp [hDu, hEu]; ring
      rw [rat_deriv_poly_div, poly_div_eq_iff 0 (pow_ne_zero 2 hB₄s) (pow_ne_zero 3 hEcn)]
      have hc := congrArg (C κ⁻¹ * ·.comp (C 26 * X)) hd4
      simp only [mul_comp, sub_comp, pow_comp, C_comp, hsc, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ hκ, C_1, one_mul] at hc
      have h26 : C (26 * κ)⁻¹ * C (26 : ℂ) = C κ⁻¹ := by rw [← C_mul]; congr 1; field_simp [hκ]
      have hda : derivative A₄s = C κ⁻¹ * (derivative A₄).comp (C 26 * X) := by
        simp only [A₄s, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp,
          derivative_X, mul_one, ← mul_assoc, h26]
      have hdb : derivative B₄s = (derivative B₄).comp (C 26 * X) * C 26 := by
        simp only [B₄s, derivative_comp, derivative_mul, derivative_C, derivative_X,
          zero_mul, zero_add, mul_one]; ring
      rw [hda, hdb, show A₄s = C (26 * κ)⁻¹ * A₄.comp (C 26 * X) from rfl,
        show B₄s = B₄.comp (C 26 * X) from rfl,
        show C (26 * κ)⁻¹ * A₄.comp (C 26 * X) * ((derivative B₄).comp (C 26 * X) * C 26) =
          (C (26 * κ)⁻¹ * C 26) * (A₄.comp (C 26 * X) * (derivative B₄).comp (C 26 * X)) by ring,
        h26, ← hc]; ring
    have hpr3 (k : ℕ) (hk : k ≤ 3) : toMero 0 (φ k) ∈ ratSubfield 0 := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · exact toMero_congr hφ.1 ▸ const_mem_ratSubfield 0 0
      · exact toMero_congr hφ1 ▸ id_mem_ratSubfield 0
      · exact hφ2r
      · exact hφ3r
    obtain ⟨k₀, _, hmin, hknr, hpre, hnLE, hpost⟩ :=
      (autonomous_rational_log_barrier P₅ Q₅ hcop₅ hQ₅0 hφ').2.2.2.2 ⟨4, h4nr⟩
    obtain rfl : k₀ = 4 := by
      by_contra h; exact (lt_or_gt_of_ne h).elim (fun l => hknr (hpr3 k₀ (by omega)))
        (fun g => h4nr (hmin 4 g))
    exact ⟨hpr3, fun k hk => hpre k (by omega), hnLE, hpost⟩
open Finset in
private lemma powSubLo {m : ℕ} (hm : 2 ≤ m) {w : ℂ} (hw : ‖w‖ ≤ (4 * (m : ℝ))⁻¹) :
    (m : ℝ) / 2 * ‖w‖ ≤ ‖(1 + w) ^ m - 1‖ := by
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmw : (m : ℝ) * ‖w‖ ≤ 1 / 4 := by
    calc (m : ℝ) * ‖w‖ ≤ m * (4 * (m : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hw hmp.le
      _ = 1 / 4 := by field_simp [hmp.ne']
  have hsp : (1 + w) ^ m - 1 = m * w + ∑ k ∈ Icc 2 m, (m.choose k : ℂ) * w ^ k := by
    rw [add_comm 1 w, add_pow, show range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      sum_insert (by simp), sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_one,
      Nat.choose_one_right, add_sub_cancel_left]
    rw [mul_comm w]; exact congrArg _ (sum_congr rfl fun _ _ => mul_comm _ _)
  have hch : ∀ k : ℕ, (m.choose (k + 2) : ℝ) ≤ (m : ℝ) ^ (k + 2) / 2 := Nat.rec
    (by rw [Nat.choose_two_right, Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_pred_self m))
          (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), pow_two]
        simp only [Nat.cast_one, Nat.cast_ofNat]; linarith [hmp])
    fun k ih => by
      have h1 : (m.choose (k + 3) : ℝ) * (k + 3 : ℕ) = m.choose (k + 2) * (m - (k + 2) : ℕ) := by
        exact_mod_cast Nat.choose_succ_right_eq m (k + 2)
      have hsub : ((m - (k + 2) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m (k + 2)
      have h2 : (m.choose (k + 3) : ℝ) * (k + 3 : ℕ) ≤ m ^ (k + 2) / 2 * m := by
        rw [h1]; exact mul_le_mul ih hsub (by positivity) (by positivity)
      have he : (m ^ (k + 2) / 2 * m : ℝ) = m ^ (k + 3) / 2 := by rw [pow_succ]; ring
      calc (m.choose (k + 3) : ℝ) ≤ (m.choose (k + 3) : ℝ) * (k + 3 : ℕ) :=
            le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ k + 3))
        _ ≤ m ^ (k + 3) / 2 := he ▸ h2
  have hrem : ‖∑ k ∈ Icc 2 m, (m.choose k : ℂ) * w ^ k‖ ≤ (m : ℝ) / 2 * ‖w‖ := by
    refine (norm_sum_le _ _).trans
      ((sum_le_sum (g := fun k => (m : ℝ) * ‖w‖ / 2 * (1 / 4) ^ (k - 2 + 1))
        fun k hk => ?_).trans ?_)
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by have := mem_Icc.mp hk; omega⟩
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      calc (m.choose (j + 2) : ℝ) * ‖w‖ ^ (j + 2) ≤ m ^ (j + 2) / 2 * ‖w‖ ^ (j + 2) :=
            mul_le_mul_of_nonneg_right (hch j) (by positivity)
        _ = m * ‖w‖ / 2 * (m * ‖w‖) ^ (j + 1) := by
            rw [div_mul_eq_mul_div, ← mul_pow, pow_succ']; ring
        _ ≤ m * ‖w‖ / 2 * (1 / 4) ^ (j + 2 - 2 + 1) := mul_le_mul_of_nonneg_left
            (by simpa using pow_le_pow_left₀ (by positivity) hmw (j + 1)) (by positivity)
    · rw [← mul_sum]
      have hgs : (∑ k ∈ Icc 2 m, (1 / 4 : ℝ) ^ (k - 2 + 1)) ≤ 1 := by
        have : ∑ k ∈ Icc 2 m, (1 / 4 : ℝ) ^ (k - 2 +
          1) = (1 / 4) * ∑ j ∈ range (m - 1), (1 / 4) ^ j := by
          rw [mul_sum]; exact sum_bij (fun k _ => k - 2)
            (fun k hk => mem_range.mpr (by have := mem_Icc.mp hk; omega))
            (fun _ h1 _ h2 _ => by have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega)
            (fun j hj => ⟨j + 2, mem_Icc.mpr (by have := mem_range.mp hj; omega), by omega⟩)
            (fun _ _ => by rw [pow_succ'])
        rw [this, geom_sum_eq (by norm_num), show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num]
        have : (0 : ℝ) ≤ (1 / 4) ^ (m - 1) := by positivity
        linarith
      nlinarith [mul_nonneg hmp.le (norm_nonneg w)]
  have ht := norm_add_le ((1 + w) ^ m - 1) (-(∑ k ∈ Icc 2 m, (m.choose k : ℂ) * w ^ k))
  rw [hsp, add_neg_cancel_right, norm_neg, norm_mul, Complex.norm_natCast] at ht
  rw [← hsp] at ht; linarith
open Finset Metric in
private lemma cResHm {m : ℕ} (hm : 2 ≤ m) :
    let ρ : ℝ := (4 * (m : ℝ))⁻¹
    ∃ L : ℝ, 0 < L ∧ cRes 0 ρ
      (fun w => ((m - 1 : ℕ) : ℂ) * (((1 + w) ^ m - 1) / (1 + w) ^ (m - 1))⁻¹ ^ m) = L := by
  intro ρ; have hρp : 0 < ρ := by dsimp [ρ]; positivity
  have hnρ : ‖(ρ : ℂ)‖ = ρ := by simp [abs_of_pos hρp]
  obtain ⟨A, cm, hcm, hSd⟩ := cycDecomp (r := m) (m := m) (q := m - 1) (by omega) hm (Or.inl rfl)
  obtain ⟨hup, hui, huf⟩ := rtUProps (by omega : 1 ≤ m)
  refine ⟨(m - 1 : ℕ) * cm, mul_pos (Nat.cast_pos.mpr (by omega)) hcm, ?_⟩
  have hwm {w : ℂ} (hw : ‖w‖ = ρ) : (1 + w) ^ m ≠ 1 := fun h => by
    have := powSubLo hm hw.le; rw [h, sub_self, norm_zero, hw] at this
    nlinarith [show (0 : ℝ) < m from Nat.cast_pos.mpr (by omega)]
  let G (w : ℂ) : ℂ := (1 + w) ^ ((m - 1) * m) / ((1 + w) ^ m - 1) ^ m -
    cm * (m / ((1 + w) ^ m - 1))
  have hF0 : cRes 0 ρ G = 0 := cRes_deriv_zero
    (fun w => (1 + w) * eval ((1 + w) ^ m - 1) A / ((1 + w) ^ m - 1) ^ (m - 1)) G fun u hu => by
      have hnu : ‖0 + (ρ : ℂ) * u‖ = ρ := by rw [zero_add, norm_mul, hnρ, hu, mul_one]
      have hd0 := ((hSd _ (hwm hnu)).comp (0 + (ρ : ℂ) * u)
        ((hasDerivAt_id _).const_add 1)).congr_deriv (mul_one _)
      simpa only [Function.comp_def, id, if_neg (show m - 1 ≠ m by omega), add_zero] using hd0
  have hgt {l : ℕ} (hl : l < m) (hl0 : l ≠ 0) : ρ < ‖rtU m ^ l - 1‖ := by
    by_contra hle; have hlb := powSubLo hm (not_lt.mp hle)
    rw [add_sub_cancel, hup l, sub_self, norm_zero] at hlb
    exact hl0 (hui l hl 0 (by omega) (by simpa using sub_eq_zero.mp (norm_eq_zero.mp
      (by nlinarith [norm_nonneg (rtU m ^ l - 1),
        show (0 : ℝ) < m from Nat.cast_pos.mpr (by omega)]))))
  let Pf (w : ℂ) : ℂ := ∑ l ∈ range m, (cm : ℂ) * rtU m ^ l * (w - (rtU m ^ l - 1))⁻¹
  have hP1 : cRes 0 ρ Pf = cm := by
    have h1 := cRes_sum_inv (z₀ := 0) (Complex.ofReal_ne_zero.mpr hρp.ne')
      ((range m).image fun l => rtU m ^ l - 1) (fun p => (cm : ℂ) * (p + 1)) fun p hp => by
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hp; rw [sub_zero, hnρ]
        exact if h : l = 0 then by simp [h, hρp.ne] else (hgt (mem_range.mp hl) h).ne'
    simp only [sum_image fun a ha b hb e => hui a (mem_range.mp ha) b (mem_range.mp hb)
      (sub_left_injective e), sub_add_cancel, sub_zero, hnρ] at h1
    rw [show Pf = _ from rfl, h1, sum_eq_single 0 (fun l hl h =>
      if_neg (not_lt.mpr (hgt (mem_range.mp hl) h).le)) (by simp; omega)]; simp [hρp]
  have hc1 {u : ℂ} : ContinuousWithinAt (fun x : ℂ => 1 + (0 + (ρ : ℂ) * x)) (sphere 0 1) u :=
    continuousWithinAt_const.add (continuousWithinAt_const.add
      (continuousWithinAt_const.mul continuousWithinAt_id))
  have hciG : CircleIntegrable (fun u => G (0 + ρ * u)) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun u hu => by
      have hu1 : ‖u‖ = 1 := by simpa using hu
      have hnu : ‖0 + (ρ : ℂ) * u‖ = ρ := by rw [zero_add, norm_mul, hnρ, hu1, mul_one]
      have hm0 := sub_ne_zero.mpr (hwm hnu)
      exact ((hc1.pow _).div (((hc1.pow m).sub continuousWithinAt_const).pow m)
        (pow_ne_zero m hm0)).sub (continuousWithinAt_const.mul
          (continuousWithinAt_const.div ((hc1.pow m).sub continuousWithinAt_const) hm0))
  have hciP : CircleIntegrable (fun u => Pf (0 + ρ * u)) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one <| continuousOn_finsetSum _ fun l _ u hu =>
      continuousWithinAt_const.mul
        (((continuousWithinAt_const.add (continuousWithinAt_const.mul continuousWithinAt_id)).sub
          continuousWithinAt_const).inv₀ fun h0 => by
            have hu1 : ‖u‖ = 1 := by simpa using hu
            have hnu : ‖0 + (ρ : ℂ) * u‖ = ρ := by rw [zero_add, norm_mul, hnρ, hu1, mul_one]
            have he : 0 + (ρ : ℂ) * u - (rtU m ^ l - 1) = 0 := h0
            exact hwm hnu (by
              rw [show 1 + (0 + (ρ : ℂ) * u) = rtU m ^ l by linear_combination he, hup]))
  refine (cRes_congr fun u hu => ?_).trans (?_ : cRes 0 ρ (fun w => (m - 1 : ℕ) * (G w + Pf w)) = _)
  · have hnu : ‖0 + (ρ : ℂ) * u‖ = ρ := by rw [zero_add, norm_mul, hnρ, hu, mul_one]
    simp only [G, Pf, inv_div, div_pow, ← pow_mul, huf _ (hwm hnu)]
    congr 1; rw [mul_sum, show ∀ a b c : ℂ, a - b + c = a + (c - b) by intros; ring]
    refine (add_zero _).symm.trans (congrArg (_ + ·) (sub_eq_zero.mpr ?_).symm)
    exact sum_congr rfl fun l _ => by
      rw [show 1 + (0 + (ρ : ℂ) * u) - rtU m ^ l = 0 + ρ * u - (rtU m ^ l - 1) by ring]; ring
  · have : cRes 0 ρ (fun w => ((m - 1 : ℕ) : ℂ) * (G w + Pf w)) =
        (m - 1 : ℕ) * (cRes 0 ρ G + cRes 0 ρ Pf) := by
      simp only [cRes, circleIntegral.integral_const_mul, circleIntegral.integral_add hciG hciP];
        ring
    rw [this, hF0, hP1]; push_cast; ring
open Finset in
private lemma invPowBd {m : ℕ} {a b : ℂ} (hb : 0 < ‖b‖) (hd : ‖a - b‖ ≤ ‖b‖ / 2) :
    ‖a⁻¹ ^ m - b⁻¹ ^ m‖ ≤ m * 4 ^ m * (‖b‖ ^ (m + 1))⁻¹ * ‖a - b‖ := by
  have hba : ‖b‖ / 2 ≤ ‖a‖ := by
    have := norm_add_le a (b - a); rw [add_sub_cancel, norm_sub_rev] at this; linarith
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith); have hb0 := norm_pos_iff.mp hb
  have htl : b ^ m - a ^ m = (∑ k ∈ range m, b ^ k * a ^ (m - 1 - k)) * (b - a) := by
    induction m with
    | zero => simp
    | succ n ih =>
      simp only [Nat.add_sub_cancel]
      rw [sum_range_succ', pow_zero, one_mul, Nat.sub_zero, add_mul]
      have : (∑ k ∈ range n, b ^ (k + 1) * a ^ (n - (k + 1))) * (b - a) =
          b * (b ^ n - a ^ n) := by
        rw [ih, ← mul_assoc]; refine congrArg (· * (b - a)) ?_
        rw [mul_sum]; exact sum_congr rfl fun k _ => by
          rw [pow_succ' b, mul_assoc]; exact congrArg (fun e => b * (b ^ k * a ^ e)) (by omega)
      rw [this]; ring
  have hid : a⁻¹ ^ m - b⁻¹ ^ m = (b - a) * (a ^ m * b ^ m)⁻¹ *
      ∑ k ∈ range m, b ^ k * a ^ (m - 1 - k) := by
    rw [inv_pow, inv_pow, inv_sub_inv (pow_ne_zero m ha0) (pow_ne_zero m hb0), htl,
      div_eq_mul_inv]; ring
  rcases Nat.eq_zero_or_pos m with rfl | hmp
  · simp
  · rw [hid, norm_mul, norm_mul, norm_sub_rev b a, norm_inv, norm_mul, norm_pow, norm_pow]
    have hsm : ‖∑ k ∈ range m, b ^ k * a ^ (m - 1 - k)‖ ≤ m * (2 * ‖b‖) ^ (m - 1) := by
      have ha2 : ‖a‖ ≤ 2 * ‖b‖ := by
        have := norm_add_le b (a - b); rw [add_sub_cancel] at this; linarith
      refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk => ?_).trans
        (by rw [sum_const, card_range, nsmul_eq_mul]))
      change ‖b ^ k * a ^ (m - 1 - k)‖ ≤ (2 * ‖b‖) ^ (m - 1)
      rw [norm_mul, norm_pow, norm_pow]
      exact (mul_le_mul (pow_le_pow_left₀ hb.le (show ‖b‖ ≤ 2 * ‖b‖ by linarith) k)
        (pow_le_pow_left₀ (norm_nonneg a) ha2 _) (by positivity) (by positivity)).trans
        (le_of_eq (by rw [← pow_add]; exact congrArg _ (by have := mem_range.mp hk; omega)))
    have hai : (‖a‖ ^ m * ‖b‖ ^ m)⁻¹ ≤ 2 ^ m * (‖b‖ ^ (2 * m))⁻¹ := by
      have := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hba m) (pow_nonneg hb.le m))
      rwa [div_pow, ← mul_div_right_comm, ← pow_add, ← two_mul, inv_div, div_eq_mul_inv] at this
    calc ‖a - b‖ * (‖a‖ ^ m * ‖b‖ ^ m)⁻¹ * _
        ≤ ‖a - b‖ * (2 ^ m * (‖b‖ ^ (2 * m))⁻¹) * (m * (2 * ‖b‖) ^ (m - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hai (norm_nonneg _)) hsm
            (norm_nonneg _) (by positivity)
      _ ≤ _ := by
          rw [mul_pow, show (2 : ℝ) ^ m * (‖b‖ ^ (2 * m))⁻¹ = 2 ^ m * (‖b‖ ^ (m + 1))⁻¹ *
            (‖b‖ ^ (m - 1))⁻¹ by
            rw [mul_assoc, ← mul_inv, ← pow_add, show m + 1 + (m - 1) = 2 * m by omega]]
          have h1 : (‖b‖ ^ (m - 1))⁻¹ * ‖b‖ ^ (m - 1) = 1 := inv_mul_cancel₀ (pow_ne_zero _ hb.ne')
          have : ‖a - b‖ * (2 ^ m * (‖b‖ ^ (m + 1))⁻¹ * (‖b‖ ^ (m - 1))⁻¹) *
              (m * (2 ^ (m - 1) * ‖b‖ ^ (m - 1))) =
              m * (2 ^ m * 2 ^ (m - 1)) * (‖b‖ ^ (m + 1))⁻¹ * ‖a - b‖ := by
            linear_combination m * 2 ^ m * 2 ^ (m - 1) * (‖b‖ ^ (m + 1))⁻¹ * ‖a - b‖ * h1
          rw [this]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) (norm_nonneg _)
          calc (2 : ℝ) ^ m * 2 ^ (m - 1) ≤ 2 ^ m * 2 ^ m :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
                  (by positivity)
            _ = 4 ^ m := by rw [← mul_pow]; norm_num
open Finset in
private lemma pfAnnBd (P₁ : ℂ[X]) (S : Finset ℂ) (q : ℂ) (M : ℂ → ℕ) (d : ℂ → ℕ → ℂ) (K : ℕ)
    (hMq : M q ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ p ∈ S, p ≠ q → 2 * δ ≤ ‖p - q‖) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {r : ℝ}, 0 < r → r ≤ δ → ∀ {y : ℂ}, r ≤ ‖y - q‖ → ‖y - q‖ ≤ δ →
      ‖eval y P₁ + ∑ p ∈ S, ∑ j ∈ Icc 1 (M p), d p j / (y - p) ^ j‖ ≤ C₀ * (r ^ K)⁻¹ := by
  let Cp : ℝ := ∑ k ∈ range (P₁.natDegree + 1), ‖P₁.coeff k‖ * (‖q‖ + 1) ^ k
  have hCp0 : 0 ≤ Cp := sum_nonneg fun _ _ => by positivity
  refine ⟨Cp + ∑ p ∈ S, ∑ j ∈ Icc 1 (M p), ‖d p j‖ * if p = q then 1 else (δ ^ j)⁻¹,
    add_nonneg hCp0 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity),
    fun {r} hr0 hrδ {y} hry hyδ => ?_⟩
  have hr1 : r ≤ 1 := hrδ.trans hδ1
  have h1r : (1 : ℝ) ≤ (r ^ K)⁻¹ := one_le_inv_iff₀.mpr ⟨pow_pos hr0 K, pow_le_one₀ hr0.le hr1⟩
  have hPc : ‖eval y P₁‖ ≤ Cp := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow P₁, eval_finsetSum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    simp only [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y)
      (by have := norm_add_le q (y - q); rw [add_sub_cancel] at this; linarith) k) (norm_nonneg _)
  rw [add_mul]; refine (norm_add_le _ _).trans (add_le_add
    (hPc.trans (le_mul_of_one_le_right hCp0 h1r)) ?_)
  rw [sum_mul]; refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [sum_mul]; refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_div, norm_pow, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hpq : p = q
  · subst hpq; rw [if_pos rfl, one_mul]
    exact (inv_anti₀ (pow_pos hr0 j) (pow_le_pow_left₀ hr0.le hry j)).trans
      (inv_anti₀ (pow_pos hr0 K) (pow_le_pow_of_le_one hr0.le hr1 ((mem_Icc.mp hj).2.trans hMq)))
  · rw [if_neg hpq]; refine (inv_anti₀ (pow_pos hδ0 j) (pow_le_pow_left₀ hδ0.le ?_ j)).trans
      (le_mul_of_one_le_right (by positivity) h1r)
    have := norm_add_le (y - p) (q - y); rw [show y - p + (q - y) = -(p - q) by ring,
      norm_neg, norm_sub_rev q y] at this; linarith [hsep p hp hpq]
private lemma noCircPole {A B : ℂ[X]} (hB : B ≠ 0) (hcop : IsCoprime A B) {z₀ r₀ : ℂ}
    {g : ℂ → ℂ} {V : Set ℂ} (hVo : IsOpen V) (hc : ∀ u : ℂ, ‖u‖ = 1 → z₀ + r₀ * u ∈ V)
    (hga : AnalyticOnNhd ℂ g V) (heq : ∀ z ∈ V, eval z B ≠ 0 →
      eval z (derivative A * B - A * derivative B) / eval z (B ^ 2) = g z) :
    ∀ p ∈ B.roots.toFinset, ‖p - z₀‖ ≠ ‖r₀‖ := fun p hp hn => by
  have hpV : p ∈ V := by
    rcases eq_or_ne r₀ 0 with rfl | hr0
    · simpa [sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hn))] using hc 1 norm_one
    · simpa [mul_div_cancel₀ _ hr0] using hc ((p - z₀) / r₀)
        (by rw [norm_div, hn, div_self (norm_pos_iff.mpr hr0).ne'])
  obtain ⟨B₁, W, hmb, hBf, hB₁p, hWp, hWf⟩ :=
    ratPole hB hcop ((mem_roots hB).mp (Multiset.mem_toFinset.mp hp))
  set k := B.rootMultiplicity p - 1
  have hlim : ∀ᶠ z in 𝓝[≠] p, g z * (z - p) ^ (k + 2) = eval z W / eval z B₁ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hVo.mem_nhds hpV),
      nhdsWithin_le_nhds (B₁.continuous.continuousAt.eventually_ne hB₁p)] with z hzp hzV hzB1
    have hzp' := sub_ne_zero.mpr hzp
    rw [← heq z hzV (by rw [hBf]; simp [hzp', hzB1]), hWf, hBf,
      show B.rootMultiplicity p = k + 1 by omega]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rw [show ((z - p) ^ (k + 1) * eval z B₁) ^ 2 = (z - p) ^ k * (z - p) ^ (k + 2) *
      eval z B₁ ^ 2 by ring]; field_simp [pow_ne_zero k hzp', pow_ne_zero (k + 2) hzp', hzB1]
  have ht1 : Tendsto (fun z => g z * (z - p) ^ (k + 2)) (𝓝[≠] p) (𝓝 0) := by
    have hc0 : ContinuousAt (fun z => g z * (z - p) ^ (k + 2)) p :=
      (hga p hpV).continuousAt.mul ((continuousAt_id.sub continuousAt_const).pow (k + 2))
    simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun z => eval z W / eval z B₁ ^ 2) (𝓝[≠] p) (𝓝 (eval p W / eval p B₁ ^ 2)) :=
    (W.continuous.continuousAt.div (B₁.continuous.continuousAt.pow 2)
      (pow_ne_zero 2 hB₁p)).tendsto.mono_left nhdsWithin_le_nhds
  exact div_ne_zero hWp (pow_ne_zero 2 hB₁p) (tendsto_nhds_unique (ht1.congr' hlim) ht2).symm
private lemma ratCircResZero {A B : ℂ[X]} (hB : B ≠ 0) (hcop : IsCoprime A B) {V : Set ℂ}
    (hVo : IsOpen V) {g : ℂ → ℂ} (lam z₀ r₀ : ℂ) (hv : ∀ u, ‖u‖ = 1 → z₀ + r₀ * u ∈ V)
    (hga : ∀ z ∈ V, AnalyticAt ℂ (fun t => g t + lam) z)
    (hgc : ContinuousOn (fun u => g (z₀ + r₀ * u)) (Metric.sphere 0 1))
    (hAB : ∀ z ∈ V, eval z B ≠ 0 →
      eval z (derivative A * B - A * derivative B) / eval z (B ^ 2) =
        g z + lam) : cRes z₀ r₀ g = 0 := by
  have hnoB := noCircPole hB hcop hVo hv hga hAB
  have hBnz {u : ℂ} (hu : ‖u‖ = 1) : eval (z₀ + r₀ * u) B ≠ 0 := fun h0 =>
    hnoB _ (Multiset.mem_toFinset.mpr ((mem_roots hB).mpr h0)) (by simp [hu])
  have h2 : cRes z₀ r₀ (fun _ => lam) = 0 := cRes_deriv_zero (lam * ·) _ fun u _ => by
    simpa using (hasDerivAt_id (z₀ + r₀ * u)).const_mul lam
  have h3 : cRes z₀ r₀ (fun t => g t + lam) = 0 :=
    (cRes_congr fun u hu => (hAB _ (hv u hu) (hBnz hu)).symm).trans
      (cRes_deriv_zero (fun z => eval z A / eval z B)
        (fun z => eval z (derivative A * B - A * derivative B) / eval z (B ^ 2)) fun u hu =>
        ((A.hasDerivAt _).fun_div (B.hasDerivAt _) (hBnz hu)).congr_deriv
          (by simp [eval_sub, eval_mul, eval_pow]))
  dsimp only [cRes] at h2 h3 ⊢
  rwa [circleIntegral.integral_add (hgc.circleIntegrable zero_le_one)
    (circleIntegrable_const _ _ _), mul_add, mul_add, h2, add_zero] at h3
private lemma genCircStep {S : Finset ℂ} {f Fr fr : ℂ → ℂ} {f₀ q c c₀ lam α : ℂ} {m : ℕ}
    {δ CF₀ Cf L ε₀ : ℝ} {A₃ B₃ : ℂ[X]} (hm2 : 2 ≤ m) (hc0 : c ≠ 0) (hl0 : lam ≠ 0)
    (hδ1 : δ ≤ 1) (hsep : ∀ p ∈ S, p ≠ q → 2 * δ ≤ ‖p - q‖)
    (hCF₀ : 0 ≤ CF₀) (hCf : 0 ≤ Cf)
    (hfsp : ∀ {y : ℂ}, (∀ p ∈ S, y ≠ p) → f y = c / (y - q) ^ m + fr y)
    (hFrb : ∀ {r : ℝ}, 0 < r → r ≤ δ → ∀ {y : ℂ}, r ≤ ‖y - q‖ → ‖y - q‖ ≤ δ →
      ‖Fr y‖ ≤ CF₀ * (r ^ (m - 2))⁻¹)
    (hfrb : ∀ {r : ℝ}, 0 < r → r ≤ δ → ∀ {y : ℂ}, r ≤ ‖y - q‖ → ‖y - q‖ ≤ δ →
      ‖fr y‖ ≤ Cf * (r ^ (m - 1))⁻¹)
    (hLp : 0 < L) (hLeq : let ρ : ℝ := (4 * (m : ℝ))⁻¹
      cRes 0 ρ (fun w => ((m - 1 : ℕ) : ℂ) * (((1 + w) ^ m - 1) / (1 + w) ^ (m - 1))⁻¹ ^ m) = L)
    (hvlo : ‖lam‖ / 2 ≤ ‖f₀ + lam‖) (hvhi : ‖f₀ + lam‖ ≤ 2 * ‖lam‖)
    (hαm : α ^ m = c / ((m - 1 : ℕ) * lam)) (hα0 : α ≠ 0) (hε₀p : 0 < ε₀) (hαle : ‖α‖ ≤ ε₀)
    (hε1 : 2 * ε₀ ≤ δ)
    (hvinv : ‖f₀ + lam‖⁻¹ ≤ 2 * ((m - 1 : ℕ) / ‖c‖) * ‖α‖ ^ m)
    (hε2 : let CH : ℝ := (2 ^ m + 1) * 2 ^ (m - 1); (3 * CH + 1) * ε₀ ≤ δ)
    (hεη : let cH : ℝ := 1 / 8 / 2 ^ (m - 1)
      let Kη : ℝ := 2 * (m - 1 : ℕ) / ‖c‖ * (‖f₀‖ * ‖q‖ + (CF₀ + ‖c₀‖) * 2 ^ (m - 2)) + 1
      Kη * ε₀ ≤ cH / 4)
    (hε4 : let ρ : ℝ := (4 * (m : ℝ))⁻¹; let cH : ℝ := 1 / 8 / 2 ^ (m - 1)
      let Kη : ℝ := 2 * (m - 1 : ℕ) / ‖c‖ * (‖f₀‖ * ‖q‖ + (CF₀ + ‖c₀‖) * 2 ^ (m - 2)) + 1
      let K₄ : ℝ := 2 * ρ * (m - 1 : ℕ) * ((m : ℝ) * 4 ^ m * ((cH / 2) ^ (m + 1))⁻¹ * Kη) + 1
      K₄ * ε₀ ≤ L / 2 ^ (m - 1) / 3)
    (hε5 : let ρ : ℝ := (4 * (m : ℝ))⁻¹; let cH : ℝ := 1 / 8 / 2 ^ (m - 1)
      let K₅ : ℝ := 2 * ρ * ((m - 1 : ℕ) / ‖c‖) * (Cf * ((cH / 4) ^ (m - 1))⁻¹) + 1
      K₅ * ε₀ ≤ L / 2 ^ (m - 1) / 3)
    (hB₃ : B₃ ≠ 0) (hcop₃ : IsCoprime A₃ B₃)
    {g₂ : ℂ → ℂ} (hg₂d : ∀ t, g₂ t = lam * t + (f₀ + lam)⁻¹ *
      (-c / (m - 1 : ℕ) / ((f₀ + lam) * t - q) ^ (m - 1) + Fr ((f₀ + lam) * t) + c₀))
    (hVo : IsOpen {t | (∀ p ∈ S, (f₀ + lam) * t ≠ p) ∧ ∀ p ∈ S, g₂ t ≠ p})
    (hg₂a : ∀ {t : ℂ}, (∀ p ∈ S, (f₀ + lam) * t ≠ p) → AnalyticAt ℂ g₂ t)
    (hg₃a : ∀ z ∈ {t | (∀ p ∈ S, (f₀ + lam) * t ≠ p) ∧ ∀ p ∈ S, g₂ t ≠ p},
      AnalyticAt ℂ (fun t => f (g₂ t) + lam) z)
    (hfaV : ∀ y : ℂ, (∀ p ∈ S, y ≠ p) → ContinuousAt f y)
    (hAB : ∀ z ∈ {t | (∀ p ∈ S, (f₀ + lam) * t ≠ p) ∧ ∀ p ∈ S, g₂ t ≠ p}, eval z B₃ ≠ 0 →
      eval z (derivative A₃ * B₃ - A₃ * derivative B₃) / eval z (B₃ ^ 2) = f (g₂ z) + lam) :
    False := by
  let v := f₀ + lam; let CF := CF₀ + ‖c₀‖
  have hlp : 0 < ‖lam‖ := norm_pos_iff.mpr hl0; have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
  have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hm1c : ((m - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ρ : ℝ := (4 * (m : ℝ))⁻¹; have hρp : 0 < ρ := by positivity
  have hρle : ρ ≤ 1 / 8 := by
    dsimp [ρ]; rw [one_div]; exact inv_anti₀ (by norm_num)
      (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2])
  let cH : ℝ := 1 / 8 / 2 ^ (m - 1); have hcHp : 0 < cH := by positivity
  let CH : ℝ := (2 ^ m + 1) * 2 ^ (m - 1); have hCHp : 0 < 3 * CH + 1 := by positivity
  let Hfn (w : ℂ) : ℂ := ((1 + w) ^ m - 1) / (1 + w) ^ (m - 1)
  have hHb {w : ℂ} (hw : ‖w‖ = ρ) : cH ≤ ‖Hfn w‖ ∧ ‖Hfn w‖ ≤ CH := by
    have hlo : (1 / 2 : ℝ) ≤ ‖1 + w‖ := by
      have := norm_add_le (1 + w) (-w); simp at this; linarith
    have hhi : ‖1 + w‖ ≤ 2 := (norm_add_le 1 w).trans (by simp; linarith)
    have hnlo : (1 / 8 : ℝ) ≤ ‖(1 + w) ^ m - 1‖ := by
      have h := powSubLo hm2 hw.le; rw [hw] at h
      have : (m : ℝ) / 2 * ρ = 1 / 8 := by
        dsimp [ρ]; field_simp [show (m : ℝ) ≠ 0 by positivity]; norm_num
      linarith
    have hnhi : ‖(1 + w) ^ m - 1‖ ≤ 2 ^ m + 1 := (norm_sub_le _ _).trans
      (by rw [norm_pow, norm_one]; linarith [pow_le_pow_left₀ (norm_nonneg _) hhi m])
    dsimp [Hfn]; rw [norm_div, norm_pow]
    refine ⟨(div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (norm_nonneg _) hhi _)).trans
      (div_le_div_of_nonneg_right hnlo (by positivity)), ?_⟩
    rw [div_eq_mul_inv]; exact mul_le_mul hnhi (by
      rw [← inv_pow, show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hlo) _)
      (by positivity) (by positivity)
  let Kη : ℝ := 2 * (m - 1 : ℕ) / ‖c‖ * (‖f₀‖ * ‖q‖ + CF * 2 ^ (m - 2)) + 1
  have hKηp : 0 < Kη := by positivity
  let L₀ : ℝ := L / 2 ^ (m - 1)
  let K₄ : ℝ := 2 * ρ * (m - 1 : ℕ) * ((m : ℝ) * 4 ^ m * ((cH / 2) ^ (m + 1))⁻¹ * Kη) + 1
  let K₅ : ℝ := 2 * ρ * ((m - 1 : ℕ) / ‖c‖) * (Cf * ((cH / 4) ^ (m - 1))⁻¹) + 1
  have hK₄p : 0 < K₄ := by positivity
  have hK₅p : 0 < K₅ := add_pos_of_nonneg_of_pos (by positivity) one_pos
  let V : Set ℂ := {t | (∀ p ∈ S, v * t ≠ p) ∧ ∀ p ∈ S, g₂ t ≠ p}
  let z₀ := (q + α) / v; let r₀ := α * ρ / v
  have hnρ : ‖(ρ : ℂ)‖ = ρ := by simp [abs_of_pos hρp]
  have hch1 : cH / 4 ≤ 1 := by
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    dsimp only [cH]; linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 8) h2p]
  have hCH0 : (0 : ℝ) ≤ CH := by dsimp only [CH]; positivity
  have hcb {u : ℂ} (hu : ‖u‖ = 1) :
      let t := z₀ + r₀ * u; let b := lam / v * α * Hfn (ρ * u)
      t ∈ V ∧ ‖g₂ t - q - b‖ ≤ Kη * ‖α‖ ^ 2 ∧ cH / 2 * ‖α‖ ≤ ‖b‖ ∧
      ‖g₂ t - q - b‖ ≤ ‖b‖ / 2 ∧ cH / 4 * ‖α‖ ≤ ‖g₂ t - q‖ ∧ ‖g₂ t - q‖ ≤ δ := by
    intro t b; set w : ℂ := ρ * u
    have hw : ‖w‖ = ρ := by rw [norm_mul, hnρ, hu, mul_one]
    have h1lo : (1 / 2 : ℝ) ≤ ‖1 + w‖ := by
      have := norm_add_le (1 + w) (-w); simp at this; linarith
    have h1hi : ‖1 + w‖ ≤ 2 := (norm_add_le 1 w).trans (by simp; linarith)
    have h1w0 : 1 + w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hvt : v * t - q = α * (1 + w) := by dsimp [t, z₀, r₀, w]; field_simp [hv0]; ring
    have hvtlo : ‖α‖ / 2 ≤ ‖v * t - q‖ := by
      rw [hvt, norm_mul]; linarith [mul_le_mul_of_nonneg_left h1lo hαp.le]
    have hvthi : ‖v * t - q‖ ≤ δ := by
      rw [hvt, norm_mul]; linarith [mul_le_mul_of_nonneg_left h1hi hαp.le, hαle, hε1]
    have ht1 (p : ℂ) (hp : p ∈ S) : v * t ≠ p := fun e => by
      by_cases h : p = q; · simp [e, h] at hvtlo; linarith
      · have hs := hsep p hp h; rw [← e] at hs; linarith
    have hdec : g₂ t - q - b = -(f₀ * q) / v + v⁻¹ * (Fr (v * t) + c₀) := by
      have hce : c / (m - 1 : ℕ) = lam * α ^ m := by rw [hαm]; field_simp [hm1c, hl0]
      have hlt : lam * t - q = -(f₀ * q) / v + lam / v * α * (1 + w) := by
        have hve : v = f₀ + lam := rfl
        dsimp only [t, z₀, r₀, w]; field_simp [hv0]; linear_combination q * hve
      have hpl : v⁻¹ * (-c / (m - 1 : ℕ) / (v * t - q) ^ (m - 1)) =
          -(lam / v * α / (1 + w) ^ (m - 1)) := by
        rw [neg_div, hce, hvt, mul_pow, show α ^ m = α ^ (m - 1) * α by
          rw [← pow_succ]; exact congrArg (_ ^ ·) (by omega)]
        field_simp [hv0, pow_ne_zero (m - 1) hα0, pow_ne_zero (m - 1) h1w0]
      have hH : lam / v * α * (1 + w) - lam / v * α / (1 + w) ^ (m - 1) = b := by
        have h1p : (1 + w) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) h1w0
        have hwe : ρ * u = w := rfl
        dsimp only [b, Hfn]; rw [hwe]; field_simp [h1p]
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      rw [hg₂d t]; change lam * t + v⁻¹ *
        (-c / (m - 1 : ℕ) / (v * t - q) ^ (m - 1) + Fr (v * t) + c₀) - q - b = _
      linear_combination hlt + hpl + hH
    have hαδ : ‖α‖ ≤ δ := by linarith [hαle, hε1, hε₀p]
    have hα1 : ‖α‖ ≤ 1 := hαδ.trans hδ1
    have hFrt : ‖Fr (v * t) + c₀‖ ≤ CF * ((‖α‖ / 2) ^ (m - 2))⁻¹ :=
      (norm_add_le _ _).trans ((add_le_add
        (hFrb (half_pos hαp) (by linarith [hαδ, hαp]) hvtlo hvthi)
        (le_mul_of_one_le_right (norm_nonneg c₀)
          ((one_le_inv₀ (a := (‖α‖ / 2) ^ (m - 2)) (by positivity)).mpr
            (pow_le_one₀ (by positivity) (by linarith [hα1, hαp]))))).trans
        (le_of_eq (by dsimp only [CF]; ring)))
    have hη : ‖g₂ t - q - b‖ ≤ Kη * ‖α‖ ^ 2 := by
      rw [hdec]; refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_neg, norm_mul, norm_mul, norm_inv, div_eq_mul_inv]
      have h1 : ‖f₀‖ * ‖q‖ * ‖v‖⁻¹ ≤ 2 * ((m - 1 : ℕ) / ‖c‖) * (‖f₀‖ * ‖q‖) * ‖α‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hvinv (by positivity)).trans <| by
          rw [show ‖f₀‖ * ‖q‖ * (2 * ((m - 1 : ℕ) / ‖c‖) * ‖α‖ ^ m) =
            2 * ((m - 1 : ℕ) / ‖c‖) * (‖f₀‖ * ‖q‖) * ‖α‖ ^ m by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hαp.le hα1 hm2) (by positivity)
      have h2 : ‖v‖⁻¹ * ‖Fr (v * t) + c₀‖ ≤
          2 * ((m - 1 : ℕ) / ‖c‖) * (CF * 2 ^ (m - 2)) * ‖α‖ ^ 2 :=
        (mul_le_mul hvinv hFrt (by positivity) (by positivity)).trans (le_of_eq <| by
          have hap : ‖α‖ ^ (m - 2) ≠ 0 := pow_ne_zero _ hαp.ne'
          rw [div_pow, inv_div, show ‖α‖ ^ m = ‖α‖ ^ (m - 2) * ‖α‖ ^ 2 by
            rw [← pow_add]; exact congrArg (_ ^ ·) (by omega),
            show 2 * ((m - 1 : ℕ) / ‖c‖) * (‖α‖ ^ (m - 2) * ‖α‖ ^ 2) *
              (CF * (2 ^ (m - 2) / ‖α‖ ^ (m - 2))) =
              2 * ((m - 1 : ℕ) / ‖c‖) * (CF * 2 ^ (m - 2)) * ‖α‖ ^ 2 *
              (‖α‖ ^ (m - 2) / ‖α‖ ^ (m - 2)) by ring, div_self hap, mul_one])
      refine (add_le_add h1 h2).trans ?_
      rw [show Kη * ‖α‖ ^ 2 = (2 * ((m - 1 : ℕ) / ‖c‖) * (‖f₀‖ * ‖q‖) * ‖α‖ ^ 2 +
        2 * ((m - 1 : ℕ) / ‖c‖) * (CF * 2 ^ (m - 2)) * ‖α‖ ^ 2) + ‖α‖ ^ 2 by
          dsimp only [Kη]; ring]
      exact le_add_of_nonneg_right (sq_nonneg ‖α‖)
    obtain ⟨hHlo, hHhi⟩ := hHb hw
    have hlv1 : (1 / 2 : ℝ) ≤ ‖lam / v‖ := by
      rw [norm_div, div_le_div_iff₀ two_pos (by linarith)]; linarith
    have hlv2 : ‖lam / v‖ ≤ 2 := by rw [norm_div, div_le_iff₀ (by linarith)]; linarith
    have hblo : cH / 2 * ‖α‖ ≤ ‖b‖ := by
      dsimp [b]; rw [norm_mul, norm_mul]
      linarith [mul_le_mul (mul_le_mul_of_nonneg_right hlv1 hαp.le) hHlo hcHp.le (by
        positivity)]
    have hbhi : ‖b‖ ≤ 2 * CH * ‖α‖ := by
      dsimp [b]; rw [norm_mul, norm_mul]
      linarith [mul_le_mul (mul_le_mul_of_nonneg_right hlv2 hαp.le) hHhi (norm_nonneg _) (by
        positivity)]
    have hηc : Kη * ‖α‖ ^ 2 ≤ cH / 4 * ‖α‖ := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hαle hKηp.le).trans hεη) hαp.le
    have hglo : cH / 4 * ‖α‖ ≤ ‖g₂ t - q‖ := by
      have := norm_add_le (g₂ t - q) (-(g₂ t - q - b))
      rw [show g₂ t - q + -(g₂ t - q - b) = b by ring, norm_neg] at this; linarith
    have hghi : ‖g₂ t - q‖ ≤ δ := by
      have := norm_add_le b (g₂ t - q - b); rw [add_sub_cancel] at this
      have h31 : ‖b‖ + ‖g₂ t - q - b‖ ≤ (3 * CH + 1) * ‖α‖ := by
        linarith [mul_nonneg hCH0 hαp.le, mul_le_mul_of_nonneg_right hch1 hαp.le]
      exact (this.trans h31).trans ((mul_le_mul_of_nonneg_left hαle hCHp.le).trans hε2)
    exact ⟨⟨ht1, fun p hp e => by
        by_cases h : p = q; · simp [e, h] at hglo; linarith [mul_pos hcHp hαp]
        · have hs := hsep p hp h; rw [← e] at hs; linarith⟩,
      hη, hblo, by linarith, hglo, hghi⟩
  have hci1 : ContinuousOn (fun u => f (g₂ (z₀ + r₀ * u))) (Metric.sphere 0 1) := fun u hu =>
    have hu1 : ‖u‖ = 1 := by simpa using hu
    (ContinuousAt.comp (g := f) (f := fun x : ℂ => g₂ (z₀ + r₀ * x)) (hfaV _ (hcb hu1).1.2)
      (ContinuousAt.comp (g := g₂) (f := fun x : ℂ => z₀ + r₀ * x)
        (hg₂a (hcb hu1).1.1).continuousAt
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))).continuousWithinAt
  have hfg0 : cRes z₀ r₀ (fun t => f (g₂ t)) = 0 :=
    ratCircResZero hB₃ hcop₃ hVo lam z₀ r₀ (fun _ hu => (hcb hu).1) hg₃a hci1 hAB
  let mFn (t : ℂ) : ℂ := c * (lam / v * α * Hfn ((t - z₀) * (v / α)))⁻¹ ^ m
  have harg {u : ℂ} : (z₀ + r₀ * u - z₀) * (v / α) = ρ * u := by
    dsimp [r₀]; field_simp [hv0, hα0]; ring
  have hmn : α⁻¹ * cRes z₀ r₀ mFn = (v / lam) ^ (m - 1) * L := by
    rw [← hLeq]; dsimp only [cRes, mFn]
    have hci : circleIntegral (fun u => c * (lam / v * α *
        Hfn ((z₀ + r₀ * u - z₀) * (v / α)))⁻¹ ^ m) 0 1 = (v / lam) ^ m * lam *
        circleIntegral (fun u => ((m - 1 : ℕ) : ℂ) * (Hfn (0 + ρ * u))⁻¹ ^ m) 0 1 := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr zero_le_one fun u _ => ?_
      have h2 : (lam / v * α * Hfn (ρ * u))⁻¹ ^ m =
          (v / lam) ^ m * (α ^ m)⁻¹ * (Hfn (ρ * u))⁻¹ ^ m := by
        rw [mul_inv, mul_pow, mul_inv, mul_pow, inv_div, inv_pow α m]
      have h1 : α ^ m * (α ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero m hα0)
      have hc : c = (m - 1 : ℕ) * lam * α ^ m := by rw [hαm]; field_simp [hm1c, hl0]
      rw [harg, zero_add, h2, hc]
      linear_combination ((m - 1 : ℕ) : ℂ) * lam * (v / lam) ^ m * (Hfn (ρ * u))⁻¹ ^ m * h1
    dsimp only [Hfn] at hci
    rw [hci, show (v / lam) ^ m = (v / lam) ^ (m - 1) * (v / lam) by
      rw [← pow_succ]; exact congrArg (_ ^ ·) (by omega)]; dsimp only [r₀]
    set J := circleIntegral (fun u => ((m - 1 : ℕ) : ℂ) *
      (((1 + (0 + ↑ρ * u)) ^ m - 1) / (1 + (0 + ↑ρ * u)) ^ (m - 1))⁻¹ ^ m) 0 1
    have h1 : α⁻¹ * (α * ↑ρ / v) * ((v / lam) ^ (m - 1) * (v / lam) * lam * J) =
        (v / lam) ^ (m - 1) * (↑ρ * J) := by field_simp [hα0, hv0, hl0]
    linear_combination (2 * Real.pi * Complex.I)⁻¹ * h1
  have hmlo : L₀ ≤ ‖α⁻¹ * cRes z₀ r₀ mFn‖ := by
    have hvl : (1 / 2 : ℝ) ≤ ‖v / lam‖ := by
      rw [norm_div, div_le_div_iff₀ two_pos hlp]; linarith
    rw [hmn, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hLp.le]
    simpa [L₀, div_eq_mul_inv, mul_comm L, ← inv_pow] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hvl _) hLp.le
  have hci2 : ContinuousOn (fun u => mFn (z₀ + r₀ * u)) (Metric.sphere 0 1) := fun u hu => by
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have hc1 : ContinuousWithinAt (fun x : ℂ => 1 + ρ * x) (Metric.sphere 0 1) u :=
      continuousWithinAt_const.add (continuousWithinAt_const.mul continuousWithinAt_id)
    simp_rw [mFn, harg, Hfn]
    exact continuousWithinAt_const.mul (((continuousWithinAt_const.mul
      (((hc1.pow m).sub continuousWithinAt_const).div (hc1.pow (m - 1))
        (pow_ne_zero _ fun h0 => by
          have := norm_add_le (1 + (ρ : ℂ) * u) (-((ρ : ℂ) * u))
          rw [add_neg_cancel_right, show 1 + (ρ : ℂ) * u = 0 from h0, norm_one, norm_zero,
            zero_add, norm_neg, norm_mul, hnρ, hu1, mul_one] at this
          linarith))).inv₀ fun h0 => by
            have h0' : lam / v * α * Hfn (ρ * u) = 0 := h0
            have := (hcb hu1).2.2.1; rw [h0', norm_zero] at this
            linarith [mul_pos hcHp hαp]).pow m)
  have hst := cRes_diff_le (g₁ := fun t => f (g₂ t)) hci1 hci2
    (B := (‖c‖ * ((m : ℝ) * 4 ^ m * ((cH / 2) ^ (m + 1))⁻¹ * Kη) +
      Cf * ((cH / 4) ^ (m - 1))⁻¹) * (‖α‖ ^ (m - 1))⁻¹) fun u hu => by
      obtain ⟨⟨_, ht2⟩, hη, hblo, hηh, hglo, hghi⟩ := hcb hu
      rw [hfsp ht2, add_sub_right_comm]; dsimp only [mFn]
      rw [harg, div_eq_mul_inv, ← inv_pow, ← mul_sub, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_
        ((hfrb (by positivity) (hglo.trans hghi) hglo hghi).trans
          (le_of_eq (by rw [mul_pow, mul_inv, ← mul_assoc]))))
      have hbd1 : ‖(g₂ (z₀ + r₀ * u) - q)⁻¹ ^ m - (lam / v * α * Hfn (ρ * u))⁻¹ ^ m‖ ≤
          (m : ℝ) * 4 ^ m * ((cH / 2) ^ (m + 1))⁻¹ * Kη * (‖α‖ ^ (m - 1))⁻¹ := by
        refine (invPowBd (lt_of_lt_of_le (by positivity) hblo) hηh).trans
          ((mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) hblo _)) (by positivity)) hη
            (norm_nonneg _) (by positivity)).trans ?_)
        rw [mul_pow, mul_inv, show ‖α‖ ^ (m + 1) = ‖α‖ ^ (m - 1) * ‖α‖ ^ 2 by
          rw [← pow_add]; exact congrArg (_ ^ ·) (by omega), mul_inv]
        exact le_of_eq (by field_simp [hαp.ne'])
      rw [norm_mul]; simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbd1 hcp.le
  have hmlo' : L₀ ≤ ‖α‖⁻¹ * ‖cRes z₀ r₀ (fun t => f (g₂ t)) - cRes z₀ r₀ mFn‖ := by
    rwa [hfg0, zero_sub, norm_neg, ← norm_inv, ← norm_mul]
  have har : ‖α‖⁻¹ * ‖r₀‖ ≤ ρ * (2 * ((m - 1 : ℕ) / ‖c‖) * ‖α‖ ^ m) := by
    dsimp [r₀]; rw [norm_div, norm_mul, hnρ, div_eq_mul_inv, mul_assoc ‖α‖,
      inv_mul_cancel_left₀ hαp.ne']
    exact mul_le_mul_of_nonneg_left hvinv hρp.le
  have hcn : ‖α‖ ^ m * (‖α‖ ^ (m - 1))⁻¹ = ‖α‖ := by
    rw [show ‖α‖ ^ m = ‖α‖ ^ (m - 1) * ‖α‖ by
      rw [← pow_succ]; exact congrArg (_ ^ ·) (by omega)]; field_simp [hαp.ne']
  set B₀ : ℝ := ‖c‖ * ((m : ℝ) * 4 ^ m * ((cH / 2) ^ (m + 1))⁻¹ * Kη) +
    Cf * ((cH / 4) ^ (m - 1))⁻¹
  have hB0 : 0 ≤ B₀ * (‖α‖ ^ (m - 1))⁻¹ := by positivity
  have hub : ‖α‖⁻¹ * ‖cRes z₀ r₀ (fun t => f (g₂ t)) - cRes z₀ r₀ mFn‖ ≤
      (K₄ - 1) * ‖α‖ + (K₅ - 1) * ‖α‖ :=
    (mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hαp.le)).trans
      ((show ‖α‖⁻¹ * (‖r₀‖ * (B₀ * (‖α‖ ^ (m - 1))⁻¹)) ≤
          ρ * (2 * ((m - 1 : ℕ) / ‖c‖) * ‖α‖ ^ m) * (B₀ * (‖α‖ ^ (m - 1))⁻¹) by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right har hB0).trans (le_of_eq <| by
        have hc1 : ((m - 1 : ℕ) : ℝ) / ‖c‖ * ‖c‖ = (m - 1 : ℕ) := div_mul_cancel₀ _ hcp.ne'
        dsimp only [B₀, K₄, K₅]
        calc ρ * (2 * (↑(m - 1) / ‖c‖) * ‖α‖ ^ m) *
              ((‖c‖ * (↑m * 4 ^ m * ((cH / 2) ^ (m + 1))⁻¹ * Kη) +
                Cf * ((cH / 4) ^ (m - 1))⁻¹) * (‖α‖ ^ (m - 1))⁻¹)
            = (2 * ρ * (↑(m - 1) / ‖c‖ * ‖c‖) * (↑m * 4 ^ m * ((cH / 2) ^ (m + 1))⁻¹ * Kη) +
                2 * ρ * (↑(m - 1) / ‖c‖) * (Cf * ((cH / 4) ^ (m - 1))⁻¹)) *
              (‖α‖ ^ m * (‖α‖ ^ (m - 1))⁻¹) := by ring
          _ = _ := by rw [hc1, hcn]; ring))
  linarith [hmlo', hub, hαp, hLp, show 0 < L₀ by dsimp only [L₀]; positivity,
    (mul_le_mul_of_nonneg_left hαle hK₄p.le).trans hε4,
    (mul_le_mul_of_nonneg_left hαle hK₅p.le).trans hε5]
private lemma genLargeShift (P Q : ℂ[X]) (hcop : IsCoprime P Q) (hQ0 : eval (0 : ℂ) Q ≠ 0)
    (hQd : 1 ≤ Q.natDegree) :
    let f : ℂ → ℂ := fun y => eval y P / eval y Q
    ∃ R : ℝ, 0 < R ∧ ∀ lam : ℂ, R < ‖lam‖ →
      ∀ φ : ℕ → ℂ → ℂ, IsPicardSeq (fun p => f p.2 + lam) φ →
        ¬ IsLiouvilleAt (φ 4) 0 ∧ ¬ IsElementaryAt (φ 4) 0 ∧
        ¬ (IsLiouvilleElementary (φ 3) ∧ IsLiouvilleElementary (φ 4)) := by
  intro f; have hQ : Q ≠ 0 := fun h => hQ0 (by simp [h])
  have hfa (lam : ℂ) : AnalyticAt ℂ (fun p : ℂ × ℂ => f p.2 + lam) (0, 0) :=
    (AnalyticAt.comp (g := f) (f := Prod.snd) (x := (0, 0))
      ((poly_analyticAt P 0).fun_div (poly_analyticAt Q 0) hQ0) analyticAt_snd).fun_add
        analyticAt_const
  classical
  let f₀ := eval (0 : ℂ) P / eval (0 : ℂ) Q
  have hfin {lam : ℂ} {φ : ℕ → ℂ → ℂ} (hφ : IsPicardSeq (fun p => f p.2 + lam) φ)
      {k₁ : ℕ} (hk₁ : k₁ ≤ 3) (hnr : toMero 0 (φ k₁) ∉ ratSubfield 0) :
      ¬ IsLiouvilleAt (φ 4) 0 ∧ ¬ IsElementaryAt (φ 4) 0 ∧
      ¬ (IsLiouvilleElementary (φ 3) ∧ IsLiouvilleElementary (φ 4)) := by
    have hpl : IsPicardSeq (fun p => eval p.2 (P + C lam * Q) / eval p.2 Q) φ :=
      ⟨hφ.1, fun k => ⟨(hφ.2 k).1, by
        obtain ⟨ha, h0⟩ := picardSeq_analyticAt (hfa lam) hφ k
        filter_upwards [(hφ.2 k).2, (Q.continuous.continuousAt.comp ha.continuousAt).eventually_ne
          (by simpa [h0] using hQ0)] with z hd hzQ
        have hzQ' : eval (φ k z) Q ≠ 0 := hzQ
        exact hd.congr_deriv (by
          simp only [f, eval_add, eval_mul, eval_C]; field_simp [hzQ'])⟩⟩
    obtain ⟨k₀, _, hmin, -, -, hnLE, hpost⟩ := (autonomous_rational_log_barrier (P + C lam * Q) Q
      (let ⟨u, w, e⟩ := hcop; ⟨u, w - u * C lam, by linear_combination e⟩) hQ0 hpl).2.2.2.2
      ⟨k₁, hnr⟩
    have : k₀ ≤ 3 := by by_contra; exact hnr (hmin k₁ (by omega))
    exact ⟨(hpost 4 (by omega)).1, (hpost 4 (by omega)).2, fun ⟨h3, h4⟩ => by
      rcases (show k₀ = 2 ∨ k₀ = 3 by omega) with rfl | rfl <;> exact hnLE ‹_›⟩
  obtain ⟨P₀, cf, hpt, -, hcfp⟩ := partial_fractions_complex P Q hQ
  let S := Q.roots.toFinset
  have hmp {p : ℂ} (hp : p ∈ S) : 1 ≤ Q.rootMultiplicity p :=
    Nat.succ_le_of_lt ((rootMultiplicity_pos hQ).mpr ((mem_roots hQ).mp (Multiset.mem_toFinset.mp
      hp)))
  have hp0 {p : ℂ} (hp : p ∈ S) : p ≠ 0 := fun h =>
    hQ0 (by simpa [h] using (mem_roots hQ).mp (Multiset.mem_toFinset.mp hp))
  have hφ1_of {lam : ℂ} {φ : ℕ → ℂ → ℂ} (hφ : IsPicardSeq (fun p => f p.2 + lam) φ) :
      φ 1 =ᶠ[𝓝 0] fun t => (f₀ + lam) * t := eventuallyEq_of_hasDerivAt_eq
    ((hφ.2 0).1.trans (by simp)) (hφ.2 0).2
    (hφ.1.mono fun t ht => by simpa [f, f₀, ht] using (hasDerivAt_id t).const_mul (f₀ + lam))
  by_cases hres : ∃ p ∈ S, cf p 1 ≠ 0
  · obtain ⟨p₀, hp₀, hcp₀⟩ := hres
    refine ⟨‖f₀‖ + 1, by positivity, fun lam hlam φ hφ => ?_⟩
    let v := f₀ + lam
    have hv : v ≠ 0 := fun h => by rw [eq_neg_of_add_eq_zero_right h, norm_neg] at hlam; linarith
    refine hfin hφ (by omega : 2 ≤ 3) fun h2r => ?_
    let Pl := (P + C lam * Q).comp (C v * X); let Ql := Q.comp (C v * X)
    have hQl0 : eval (0 : ℂ) Ql ≠ 0 := by simpa [Ql, eval_comp] using hQ0
    have hd2 : meroDeriv 0 (toMero 0 (φ 2)) =
        toMero 0 (fun z => eval z Pl) / toMero 0 (fun z => eval z Ql) := by
      have hd2' : ∀ᶠ z in 𝓝 0, HasDerivAt (φ 2) (eval z Pl / eval z Ql) z := by
        filter_upwards [(hφ.2 1).2, hφ1_of hφ, Ql.continuous.continuousAt.eventually_ne hQl0]
          with z hd hz hzQ
        have hQz : eval (v * z) Q ≠ 0 := by simpa [Ql, eval_comp] using hzQ
        refine hd.congr_deriv ?_
        simp only [Pl, Ql, f, hz, show f₀ + lam = v from rfl, eval_comp, eval_add,
          eval_mul, eval_C, eval_X]
        field_simp [hQz]
      rw [meroDeriv_toMero_of_hasDerivAt (picardSeq_analyticAt (hfa lam) hφ 2).1 hd2',
        toMero_div (poly_analyticAt Pl 0) (poly_analyticAt Ql 0) hQl0]
    let Sv := S.image (· / v)
    have hinj : ∀ a ∈ S, ∀ b ∈ S, a / v = b / v → a = b := fun a _ b _ e => by
      simpa [mul_div_cancel₀ _ hv] using congrArg (v * ·) e
    obtain ⟨r', hr', hr'e⟩ := hiPoles (P₀.comp (C v * X) + C lam) Sv
      (fun t => Q.rootMultiplicity (v * t)) fun t j => cf (v * t) j * (v ^ j)⁻¹
    refine rat_no_deriv_of_nonzero_res 0 Sv (fun t => cf (v * t) 1 * v⁻¹)
      (Finset.mem_image_of_mem _ hp₀)
      (by rw [mul_div_cancel₀ _ hv]; exact mul_ne_zero hcp₀ (inv_ne_zero hv))
      ⟨toMero 0 (φ 2) - r', (ratSubfield 0).sub_mem h2r hr', ?_⟩
    have han (p : ℂ) (hp : p ∈ S) (j : ℕ) :
        AnalyticAt ℂ (fun z => cf p j * (v ^ j)⁻¹ / (z - p / v) ^ j) 0 :=
      analyticAt_const.fun_div ((analyticAt_id.fun_sub analyticAt_const).fun_pow j)
        (pow_ne_zero j (sub_ne_zero.mpr (div_ne_zero (hp0 hp) hv).symm))
    have hsp : toMero 0 (fun z => eval z Pl) / toMero 0 (fun z => eval z Ql) =
        toMero 0 (fun z => eval z (P₀.comp (C v * X) + C lam)) + ∑ t ∈ Sv,
          ∑ j ∈ Finset.Icc 1 (Q.rootMultiplicity (v * t)),
            toMero 0 (fun _ => cf (v * t) j * (v ^ j)⁻¹) / toMero 0 (fun z => z - t) ^ j := by
      rw [← toMero_div (poly_analyticAt Pl 0) (poly_analyticAt Ql 0) hQl0,
        toMero_congr (h := fun z => eval z (P₀.comp (C v * X) + C lam) + ∑ p ∈ S,
          ∑ j ∈ Finset.Icc 1 (Q.rootMultiplicity p), cf p j * (v ^ j)⁻¹ / (z - p / v) ^ j)
          (Ql.continuous.continuousAt.eventually_ne hQl0 |>.mono fun z hzQ => by
            have hQz : eval (v * z) Q ≠ 0 := by simpa [Ql, eval_comp] using hzQ
            simp only [Pl, Ql, eval_comp, eval_add, eval_mul, eval_C, eval_X]
            rw [show (eval (v * z) P + lam * eval (v * z) Q) / eval (v * z) Q =
              eval (v * z) P / eval (v * z) Q +
                lam by field_simp [hQz], hpt _ hQz, add_right_comm]
            exact congrArg _ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by
              rw [show v * z - p = v * (z - p / v) by field_simp [hv], mul_pow];
                field_simp [hv])),
        toMero_add (poly_analyticAt _ 0) (analyticAt_fsum _ fun p hp =>
          analyticAt_fsum _ fun j _ => han p hp j),
        toMero_sum _ _ _ fun p hp => analyticAt_fsum _ fun j _ => han p hp j, Finset.sum_image hinj]
      refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
      rw [mul_div_cancel₀ p hv, toMero_sum _ _ _ fun j _ => han p hp j]
      exact Finset.sum_congr rfl fun j _ => by
        rw [show toMero 0 (fun z => cf p j * (v ^ j)⁻¹ / (z - p / v) ^ j) = _ from
          toMero_div analyticAt_const ((analyticAt_id.fun_sub analyticAt_const).fun_pow j)
          (pow_ne_zero j (sub_ne_zero.mpr (div_ne_zero (hp0 hp) hv).symm)),
          show toMero 0 (fun z => (z - p / v) ^ j) = toMero 0 (fun z => z - p / v) ^ j from
            toMero_pow (analyticAt_id.fun_sub analyticAt_const) j]
    rw [(meroDeriv_isFieldDeriv 0).map_sub, hd2, hsp, hr'e, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht; have := mul_div_cancel₀ p hv ▸ hmp hp
    rw [show Finset.Icc 1 (Q.rootMultiplicity (v * (p / v))) =
      insert 1 (Finset.Icc 2 (Q.rootMultiplicity (v * (p / v)))) by ext; simp; omega,
      Finset.sum_insert (by simp), pow_one, pow_one, add_sub_cancel_right]
  · push Not at hres
    obtain ⟨q, hqR⟩ := IsAlgClosed.exists_root Q (natDegree_pos_iff_degree_pos.mp hQd).ne'
    have hqS : q ∈ S := Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr hqR)
    set m := Q.rootMultiplicity q; set c := cf q m
    have hc0 : c ≠ 0 := (hcfp q hqS).1 hcop
    have hm2 : 2 ≤ m := by
      have := hmp hqS; by_contra
      exact hc0 (by dsimp [c]; rw [show m = 1 by omega]; exact hres q hqS)
    have hm1p : (0 : ℝ) < (m - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hm1c : ((m - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    obtain ⟨δ, hδ0, hδ1, hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ p ∈ S, p ≠ q → 2 * δ ≤ ‖p - q‖ := by
      by_cases hne : (S.erase q).Nonempty
      · obtain ⟨p₁, hp₁, hm⟩ := (S.erase q).exists_min_image (‖· - q‖) hne
        have hd : 0 < ‖p₁ - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hp₁))
        exact ⟨min 1 (‖p₁ - q‖ / 2), lt_min one_pos (half_pos hd), min_le_left _ _, fun p hp h =>
          by linarith [hm p (Finset.mem_erase.mpr ⟨h, hp⟩), min_le_right 1 (‖p₁ - q‖ / 2)]⟩
      · exact ⟨1, one_pos, le_rfl, fun p hp h => absurd ⟨p, Finset.mem_erase.mpr ⟨h, hp⟩⟩ hne⟩
    let Mf (p : ℂ) := if p = q then m - 1 else Q.rootMultiplicity p
    let df (p : ℂ) (j : ℕ) := if j = 1 then 0 else cf p j
    let dF (p : ℂ) (j : ℕ) := -cf p (j + 1) / j
    let fr (y : ℂ) := eval y P₀ + ∑ p ∈ S, ∑ j ∈ Finset.Icc 1 (Mf p), df p j / (y - p) ^ j
    let Fr (y : ℂ) := eval y (intPoly P₀) +
      ∑ p ∈ S, ∑ j ∈ Finset.Icc 1 (Mf p - 1), dF p j / (y - p) ^ j
    have hfsp {y : ℂ} (hy : ∀ p ∈ S, y ≠ p) : f y = c / (y - q) ^ m + fr y := by
      dsimp only [f, fr]; rw [hpt y fun h0 =>
        hy y (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h0)) rfl,
        ← Finset.add_sum_erase S _ hqS, ← Finset.add_sum_erase S (fun p =>
          ∑ j ∈ Finset.Icc 1 (Mf p), df p j / (y - p) ^ j) hqS]
      have h1 : (∑ j ∈ Finset.Icc 1 m, cf q j / (y - q) ^ j) =
          c / (y - q) ^ m + ∑ j ∈ Finset.Icc 1 (Mf q), df q j / (y - q) ^ j := by
        rw [show Mf q = m - 1 from if_pos rfl,
          show Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by ext; simp; omega,
          Finset.sum_insert (by simp; omega)]
        exact congrArg (c / (y - q) ^ m + ·) (Finset.sum_congr rfl fun j _ => by
          dsimp [df]; split_ifs with h <;> simp [h, hres q hqS])
      have h2 : ∑ p ∈ S.erase q, ∑ j ∈ Finset.Icc 1 (Q.rootMultiplicity p), cf p j / (y - p) ^ j =
          ∑ p ∈ S.erase q, ∑ j ∈ Finset.Icc 1 (Mf p), df p j / (y - p) ^ j :=
        Finset.sum_congr rfl fun p hp => by
          rw [show Mf p = _ from if_neg (Finset.ne_of_mem_erase hp)]
          exact Finset.sum_congr rfl fun j _ => by
            dsimp [df]; split_ifs with h <;> simp [h, hres p (Finset.mem_of_mem_erase hp)]
      rw [h1, h2]; ring
    have hFrd {y : ℂ} (hy : ∀ p ∈ S, y ≠ p) : HasDerivAt Fr (fr y) y := by
      have hdp : HasDerivAt (fun z => eval z (intPoly P₀)) (eval y P₀) y := by
        simpa only [derivative_intPoly] using (intPoly P₀).hasDerivAt y
      refine hdp.fun_add ?_
      refine HasDerivAt.fun_sum (A' := fun p => ∑ j ∈ Finset.Icc 1 (Mf p),
          df p j / (y - p) ^ j) fun p hp =>
        (HasDerivAt.fun_sum (A' := fun j => df p (j + 1) / (y - p) ^ (j + 1))
          fun j hj => ?_).congr_deriv ?_
      · have hj1 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Finset.mem_Icc.mp hj; omega)
        have hyp := sub_ne_zero.mpr (hy p hp)
        refine (((((hasDerivAt_id y).sub_const p).pow j).inv (pow_ne_zero j hyp)).const_mul
          (dF p j)).congr_deriv ?_
        dsimp [dF]; rw [← pow_mul, show (y - p) ^ (j * 2) = (y - p) ^ (j - 1) * (y - p) ^ (j + 1)
          by rw [← pow_add]; exact congrArg (_ ^ ·) (by have := Finset.mem_Icc.mp hj; omega)]
        have hcd : cf p (j + 1) = df p (j + 1) := by
          have hjm := Finset.mem_Icc.mp hj; dsimp only [df]
          rw [if_neg (by rintro ⟨rfl, e⟩; dsimp [Mf] at hjm; omega)]
        rw [hcd]; field_simp [hj1, pow_ne_zero (j - 1) hyp, pow_ne_zero (j + 1) hyp]
      · rcases eq_or_ne (Mf p) 0 with h0 | h0
        · simp [h0]
        · rw [show Finset.Icc 1 (Mf p) = insert 1 (Finset.Icc 2 (Mf p)) by ext; simp; omega,
            Finset.sum_insert (by simp), show df p 1 = 0 from rfl, zero_div, zero_add]
          exact Finset.sum_bij (fun j _ => j + 1)
            (fun j hj => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
            (fun _ _ _ _ _ => by omega)
            (fun k hk => ⟨k - 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega),
              by have := Finset.mem_Icc.mp hk; omega⟩) fun _ _ => by simp [df]
    obtain ⟨CF₀, hCF₀, hFrb⟩ := pfAnnBd (intPoly P₀) S q (fun p => Mf p - 1) dF (m - 2)
      (by dsimp [Mf]; rw [if_pos rfl]; omega) hδ0 hδ1 hsep
    obtain ⟨Cf, hCf, hfrb⟩ := pfAnnBd P₀ S q Mf df (m - 1)
      (by dsimp [Mf]; rw [if_pos rfl]) hδ0 hδ1 hsep
    let c₀ : ℂ := c / (m - 1 : ℕ) / (-q) ^ (m - 1) - Fr 0; let CF := CF₀ + ‖c₀‖
    let ρ : ℝ := (4 * (m : ℝ))⁻¹; have hρp : 0 < ρ := by positivity
    have hρle : ρ ≤ 1 / 8 := by
      dsimp [ρ]; rw [one_div]; exact inv_anti₀ (by norm_num)
        (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2])
    obtain ⟨L, hLp, hLeq⟩ := cResHm hm2
    let cH : ℝ := 1 / 8 / 2 ^ (m - 1); have hcHp : 0 < cH := by positivity
    let CH : ℝ := (2 ^ m + 1) * 2 ^ (m - 1)
    let Kη : ℝ := 2 * (m - 1 : ℕ) / ‖c‖ * (‖f₀‖ * ‖q‖ + CF * 2 ^ (m - 2)) + 1
    let L₀ : ℝ := L / 2 ^ (m - 1)
    let K₄ : ℝ := 2 * ρ * (m - 1 : ℕ) * (m * 4 ^ m * ((cH / 2) ^ (m + 1))⁻¹ * Kη) + 1
    let K₅ : ℝ := 2 * ρ * ((m - 1 : ℕ) / ‖c‖) * (Cf * ((cH / 4) ^ (m - 1))⁻¹) + 1
    have hKηp : 0 < Kη := by positivity
    have hL₀p : 0 < L₀ := by positivity
    have hK₄p : 0 < K₄ := by positivity
    have hK₅p : 0 < K₅ := by positivity
    have hCHp : 0 < 3 * CH + 1 := by dsimp [CH]; positivity
    obtain ⟨ε₀, hε₀p, hε1, hε2, hεη, hε4, hε5⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ 2 * ε₀ ≤ δ ∧
        (3 * CH + 1) * ε₀ ≤ δ ∧ Kη * ε₀ ≤ cH / 4 ∧ K₄ * ε₀ ≤ L₀ / 3 ∧ K₅ * ε₀ ≤ L₀ / 3 := by
      let e : ℝ := min (min (δ / 2) (δ / (3 * CH + 1)))
        (min (cH / (4 * Kη)) (min (L₀ / (3 * K₄)) (L₀ / (3 * K₅))))
      have md {a b : ℝ} (hb : 0 < b) (h : e ≤ a / b) : b * e ≤ a :=
        (mul_le_mul_of_nonneg_left h hb.le).trans (mul_div_cancel₀ a hb.ne').le
      refine ⟨e, by positivity, md two_pos ((min_le_left _ _).trans (min_le_left _ _)),
        md hCHp ((min_le_left _ _).trans (min_le_right _ _)), ?_, ?_, ?_⟩
      · linarith [md (mul_pos four_pos hKηp) ((min_le_right _ _).trans (min_le_left _ _))]
      · linarith [md (mul_pos three_pos hK₄p)
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
      · linarith [md (mul_pos three_pos hK₅p)
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))]
    refine ⟨max (2 * ‖f₀‖ + 1) (‖c‖ / ((m - 1 : ℕ) * ε₀ ^ m)),
      lt_of_lt_of_le (by positivity) (le_max_left _ _), fun lam hlam φ hφ => ?_⟩
    have hlf : 2 * ‖f₀‖ + 1 < ‖lam‖ := lt_of_le_of_lt (le_max_left _ _) hlam
    have hle : ‖c‖ / ((m - 1 : ℕ) * ε₀ ^ m) < ‖lam‖ := lt_of_le_of_lt (le_max_right _ _) hlam
    have hlp : 0 < ‖lam‖ := by linarith [norm_nonneg f₀]
    have hl0 : lam ≠ 0 := norm_pos_iff.mp hlp
    let v := f₀ + lam
    have hvlo : ‖lam‖ / 2 ≤ ‖v‖ := by
      have := norm_add_le v (-f₀); rw [show v + -f₀ = lam by dsimp [v]; ring, norm_neg] at this
      linarith
    have hvhi : ‖v‖ ≤ 2 * ‖lam‖ := (norm_add_le f₀ lam).trans (by linarith)
    have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
    obtain ⟨α, hαR⟩ := IsAlgClosed.exists_root (X ^ m - C (c / ((m - 1 : ℕ) * lam)))
      (by rw [degree_X_pow_sub_C (by omega)]
          exact ne_of_gt (by exact_mod_cast (by omega : 0 < m)))
    have hαm : α ^ m = c / ((m - 1 : ℕ) * lam) := sub_eq_zero.mp (by simpa [IsRoot] using hαR)
    have hαmn : ‖α‖ ^ m = ‖c‖ / ((m - 1 : ℕ) * ‖lam‖) := by
      simpa [norm_pow, norm_div, norm_mul] using congrArg norm hαm
    have hα0 : α ≠ 0 := fun h => div_ne_zero hc0 (mul_ne_zero hm1c hl0)
      (by simpa [h, zero_pow (by omega : m ≠ 0)] using hαm.symm)
    have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα0
    have hαle : ‖α‖ ≤ ε₀ := le_of_not_gt fun hg => by
      have h1 := pow_lt_pow_left₀ hg hε₀p.le (by omega : m ≠ 0)
      rw [hαmn, lt_div_iff₀ (by positivity)] at h1; rw [div_lt_iff₀ (by positivity)] at hle
      nlinarith
    have hvinv : ‖v‖⁻¹ ≤ 2 * ((m - 1 : ℕ) / ‖c‖) * ‖α‖ ^ m :=
      (inv_anti₀ (by linarith) hvlo).trans (le_of_eq <| by
        have h1 : ‖c‖ = ‖α‖ ^ m * ((m - 1 : ℕ) * ‖lam‖) :=
          ((eq_div_iff (by positivity)).mp hαmn).symm
        field_simp [hlp.ne', hcp.ne']; linarith)
    let g₂ (t : ℂ) := lam * t + v⁻¹ * (-c / (m - 1 : ℕ) / (v * t - q) ^ (m - 1) + Fr (v * t) + c₀)
    have hg₂0 : g₂ 0 = 0 := by dsimp only [g₂, c₀]; simp only [mul_zero, zero_sub, zero_add]; ring
    have hSne : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ p ∈ S, v * t ≠ p :=
      (Filter.eventually_all_finset S).mpr fun p hp =>
        (continuous_const.mul continuous_id).continuousAt.eventually_ne (by simp [(hp0 hp).symm])
    have hφ2 : φ 2 =ᶠ[𝓝 0] g₂ := eventuallyEq_of_hasDerivAt_eq ((hφ.2 1).1.trans hg₂0.symm)
      (hφ.2 1).2 <| by
        filter_upwards [hφ1_of hφ, hSne] with t h1 ht
        have hdvt : HasDerivAt (v * ·) v t := by simpa using (hasDerivAt_id t).const_mul v
        have htq := sub_ne_zero.mpr (ht q hqS)
        have hdp : HasDerivAt (fun x => -c / (m - 1 : ℕ) / (v * x - q) ^ (m - 1))
            (c / (v * t - q) ^ m * v) t :=
          ((((hdvt.sub_const q).pow (m - 1)).inv (pow_ne_zero _ htq)).const_mul
            (-c / (m - 1 : ℕ))).congr_deriv (by
            dsimp only [Pi.pow_apply]
            rw [← pow_mul, show (v * t - q) ^ ((m - 1) * 2) = (v * t - q) ^ (m - 2) *
              (v * t - q) ^ m by rw [← pow_add]; exact congrArg (_ ^ ·) (by omega),
              show m - 1 - 1 = m - 2 by omega]
            field_simp [hm1c, pow_ne_zero (m - 2) htq, pow_ne_zero m htq])
        exact (((hasDerivAt_id t).const_mul lam).add (((hdp.add ((hFrd ht).comp t hdvt)
          ).add_const c₀).const_mul v⁻¹)).congr_deriv
          (by have hve : v = f₀ + lam := rfl; rw [h1, ← hve, hfsp ht]; field_simp [hv0]; ring)
    refine hfin hφ le_rfl fun h3r => ?_
    obtain ⟨A₃, B₃, hB₃, hcop₃, h3e⟩ := rat_coprime_repr 0 h3r
    let V : Set ℂ := {t | (∀ p ∈ S, v * t ≠ p) ∧ ∀ p ∈ S, g₂ t ≠ p}
    have hg₂a {t : ℂ} (ht : ∀ p ∈ S, v * t ≠ p) : AnalyticAt ℂ g₂ t :=
      (analyticAt_const.fun_mul analyticAt_id).fun_add <| analyticAt_const.fun_mul <|
        ((analyticAt_const.fun_div (((analyticAt_const.fun_mul analyticAt_id).fun_sub
          analyticAt_const).fun_pow _) (pow_ne_zero _ (sub_ne_zero.mpr (ht q hqS)))).fun_add
          (((poly_analyticAt _ _).fun_add (analyticAt_fsum _ fun p hp => analyticAt_fsum _
            fun j _ => analyticAt_const.fun_div ((analyticAt_id.fun_sub analyticAt_const).fun_pow
              j)
              (pow_ne_zero j (sub_ne_zero.mpr (ht p hp))))).comp (f := (v * ·))
            (analyticAt_const.fun_mul analyticAt_id))).fun_add analyticAt_const
    have hVo : IsOpen V := isOpen_iff_mem_nhds.mpr fun t ⟨h1, h2⟩ => Filter.inter_mem
      ((Filter.eventually_all_finset S).mpr fun p hp =>
        (continuous_const.mul continuous_id).continuousAt.eventually_ne (h1 p hp))
      ((Filter.eventually_all_finset S).mpr fun p hp =>
        (hg₂a h1).continuousAt.eventually_ne (h2 p hp))
    have h0V : (0 : ℂ) ∈ V :=
      ⟨fun _ hp => by simp [(hp0 hp).symm], fun _ hp => by simp [hg₂0, (hp0 hp).symm]⟩
    have hg₃a : AnalyticOnNhd ℂ (fun t => f (g₂ t) + lam) V := fun t ⟨h1, h2⟩ =>
      (((poly_analyticAt P _).fun_div (poly_analyticAt Q _) fun h0 =>
        h2 _ (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h0)) rfl).comp (hg₂a h1)).fun_add
        analyticAt_const
    have hAB : ∀ z ∈ V, eval z B₃ ≠ 0 →
        eval z (derivative A₃ * B₃ - A₃ * derivative B₃) / eval z (B₃ ^ 2) = f (g₂ z) + lam := by
      let B₂ : ℂ[X] := ∏ p ∈ S, (C v * X - C p) ^ Q.rootMultiplicity p
      have hB₂ {z : ℂ} (hz : ∀ p ∈ S, v * z ≠ p) : eval z B₂ ≠ 0 := by
        rw [eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
        simp only [eval_pow, eval_sub, eval_mul, eval_C, eval_X]
        exact pow_ne_zero _ (sub_ne_zero.mpr (hz p hp))
      let Up (p : ℂ) (j : ℕ) : ℂ[X] := (C v * X - C p) ^ (Q.rootMultiplicity p - j) *
        ∏ r ∈ S.erase p, (C v * X - C r) ^ Q.rootMultiplicity r
      have hdv {z p : ℂ} (hz : ∀ p ∈ S, v * z ≠ p) (hp : p ∈ S) {j : ℕ}
          (hj : j ≤ Q.rootMultiplicity p) (a : ℂ) :
          a / (v * z - p) ^ j = eval z (C a * Up p j) / eval z B₂ := by
        have : (C v * X - C p) ^ j * Up p j = B₂ := by
          dsimp only [Up, B₂]; rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
          exact Finset.mul_prod_erase S (fun r => (C v * X - C r) ^ Q.rootMultiplicity r) hp
        rw [← congrArg (eval z) this]; simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X]
        have h1 : (v * z - p) ^ j ≠ 0 := pow_ne_zero j (sub_ne_zero.mpr (hz p hp))
        have h2 : eval z (Up p j) ≠ 0 := fun h0 => hB₂ hz (by
          rw [← congrArg (eval z) this, eval_mul, h0, mul_zero])
        field_simp [h1, h2]
      let A₂ : ℂ[X] := C lam * X * B₂ + C v⁻¹ * (C (-c / (m - 1 : ℕ)) * Up q (m - 1) +
        ((intPoly P₀).comp (C v * X) + C c₀) * B₂ +
        ∑ p ∈ S, ∑ j ∈ Finset.Icc 1 (Mf p - 1), C (dF p j) * Up p j)
      have hg₂r {z : ℂ} (hz : ∀ p ∈ S, v * z ≠ p) : g₂ z = eval z A₂ / eval z B₂ := by
        have hBz := hB₂ hz; dsimp only [g₂, Fr, A₂]; rw [hdv hz hqS (by omega), eq_div_iff hBz]
        simp only [eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_finsetSum]
        rw [add_mul, mul_assoc (v⁻¹), add_mul, add_mul, div_mul_cancel₀ _ hBz]
        have hs : (∑ p ∈ S, ∑ j ∈ Finset.Icc 1 (Mf p - 1), dF p j / (v * z - p) ^ j) *
            eval z B₂ = ∑ p ∈ S, ∑ j ∈ Finset.Icc 1 (Mf p - 1), dF p j * eval z (Up p j) := by
          simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp =>
            Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ Q.rootMultiplicity p := by
            have := (Finset.mem_Icc.mp hj).2; dsimp [Mf] at this
            split_ifs at this <;> [subst p; skip] <;> omega
          rw [hdv hz hp hjm, eval_mul, eval_C, div_mul_cancel₀ _ hBz]
        linear_combination v⁻¹ * hs
      let D := max (P + C lam * Q).natDegree Q.natDegree
      let Ph := homPoly (P + C lam * Q) A₂ B₂ D; let Qh := homPoly Q A₂ B₂ D
      have hg₃r {z : ℂ} (hz : z ∈ V) : eval z Qh ≠ 0 ∧ f (g₂ z) +
        lam = eval z Ph / eval z Qh := by
        have hBz := hB₂ hz.1; have hQz : eval (g₂ z) Q ≠ 0 := fun h0 =>
          hz.2 _ (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h0)) rfl
        have hQh := hg₂r hz.1 ▸ homPoly_eval Q A₂ B₂ (D := D) (le_max_right _ _) hBz
        have hPh := hg₂r hz.1 ▸ homPoly_eval (P + C lam * Q) A₂ B₂ (D := D) (le_max_left _ _) hBz
        refine ⟨hQh ▸ mul_ne_zero (pow_ne_zero D hBz) hQz, ?_⟩
        rw [hPh, hQh, mul_div_mul_left _ _ (pow_ne_zero D hBz)]
        simp only [f, eval_add, eval_mul, eval_C]; field_simp [hQz]
      have hpid : (derivative A₃ * B₃ - A₃ * derivative B₃) * Qh = Ph * B₃ ^ 2 := by
        rw [← poly_div_eq_iff 0 (pow_ne_zero 2 hB₃) fun h => (hg₃r h0V).1 (by simp [h]),
          ← rat_deriv_poly_div, ← h3e, meroDeriv_toMero_of_hasDerivAt
            (picardSeq_analyticAt (hfa lam) hφ 3).1 (hφ.2 2).2]
        change _ = toMero 0 (fun z => eval z Ph) / toMero 0 (fun z => eval z Qh)
        rw [← toMero_div (poly_analyticAt Ph 0) (poly_analyticAt Qh 0) (hg₃r h0V).1]
        refine toMero_congr ?_
        filter_upwards [hφ2, hVo.mem_nhds h0V] with z e hz; exact e.symm ▸ (hg₃r hz).2
      exact fun z hz hBz => by
        rw [(hg₃r hz).2, div_eq_div_iff (by simpa using pow_ne_zero 2 hBz) (hg₃r hz).1]
        simpa using congrArg (eval z) hpid
    exact genCircStep hm2 hc0 hl0 hδ1 hsep hCF₀ hCf hfsp hFrb hfrb hLp hLeq hvlo hvhi hαm
      hα0 hε₀p
      hαle hε1 hvinv hε2 hεη hε4 hε5 hB₃ hcop₃ (fun _ => rfl) hVo hg₂a hg₃a
      (fun y hy => P.continuous.continuousAt.div Q.continuous.continuousAt fun h0 =>
        hy _ (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h0)) rfl) hAB

/-- Generic polynomial rigidity for autonomous rational vector fields, sharp at `k = 4`. -/
theorem autonomous_rational_generic_polynomial_iff (P Q : ℂ[X]) (hcop : IsCoprime P Q)
    (hQ0 : eval (0 : ℂ) Q ≠ 0) :
    let f : ℂ → ℂ := fun y => eval y P / eval y Q
    (Q.natDegree = 0 ↔
      ∀ (lam : ℂ) (φ : ℕ → ℂ → ℂ), IsPicardSeq (fun p => f p.2 + lam) φ →
        ∀ k : ℕ, IsElementaryAt (φ k) 0) ∧
    (Q.natDegree = 0 ↔
      ¬ BddAbove (norm '' {lam : ℂ | ∃ φ : ℕ → ℂ → ℂ,
        IsPicardSeq (fun p => f p.2 + lam) φ ∧ IsLiouvilleAt (φ 4) 0})) ∧
    (1 ≤ Q.natDegree → ∃ R : ℝ, 0 < R ∧ ∀ lam : ℂ, R < ‖lam‖ →
      ∀ φ : ℕ → ℂ → ℂ, IsPicardSeq (fun p => f p.2 + lam) φ →
        ¬ IsLiouvilleAt (φ 4) 0 ∧ ¬ IsElementaryAt (φ 4) 0 ∧
        ¬ (IsLiouvilleElementary (φ 3) ∧ IsLiouvilleElementary (φ 4))) ∧
    (∀ (lam : ℂ) (φ : ℕ → ℂ → ℂ), IsPicardSeq (fun p => (1 - p.2)⁻¹ ^ 2 + lam) φ →
        ∀ k ≤ 3, IsElementaryAt (φ k) 0) := by
  intro f; have hQ : Q ≠ 0 := fun h => hQ0 (by simp [h])
  have hfa (lam : ℂ) : AnalyticAt ℂ (fun p : ℂ × ℂ => f p.2 + lam) (0, 0) := by
    have hf0 : AnalyticAt ℂ (fun p : ℂ × ℂ => f p.2) (0, 0) := by
      exact AnalyticAt.comp (g := f) (f := Prod.snd) (x := (0, 0))
        ((poly_analyticAt P 0).fun_div (poly_analyticAt Q 0) hQ0) analyticAt_snd
    exact hf0.fun_add analyticAt_const
  have hpoly (hQd : Q.natDegree = 0) (lam : ℂ) (φ : ℕ → ℂ → ℂ)
      (hφ : IsPicardSeq (fun p => f p.2 + lam) φ) (k : ℕ) : IsElementaryAt (φ k) 0 := by
    let Pf := C (Q.coeff 0)⁻¹ * P + C lam
    have hfe (y : ℂ) : f y + lam = eval y Pf := by
      dsimp [f, Pf]; conv_lhs => arg 1; arg 2; rw [eq_C_of_natDegree_eq_zero hQd]
      simp [div_eq_inv_mul]
    have hk : ∀ n, ∃ R : ℂ[X], φ n =ᶠ[𝓝 0] fun z => eval z R := Nat.rec ⟨0, hφ.1.trans (by simp)⟩
      fun n ⟨R, hR⟩ => ⟨intPoly (Pf.comp R), eventuallyEq_of_hasDerivAt_eq
        ((hφ.2 n).1.trans (intPoly_eval_zero _).symm) (hφ.2 n).2 (hR.mono fun z hz => by
          simpa [derivative_intPoly, eval_comp, ← hfe,
            hz] using (intPoly (Pf.comp R)).hasDerivAt z)⟩
    exact let ⟨R, hR⟩ := hk k; (IsElementaryAt.poly R 0).congr hR.symm
  have hlarge := genLargeShift P Q hcop hQ0
  refine ⟨⟨hpoly, fun hall => by
      by_contra; obtain ⟨R, hRp, hR⟩ := hlarge (by omega)
      obtain ⟨⟨φ, hφ, -⟩, -⟩ := exists_unique_picardSeq (hfa (R + 1 : ℂ))
      exact (hR _ (by rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]; linarith) φ hφ).2.1 (hall _ φ hφ 4)⟩,
    ⟨fun hQd ⟨M, hM⟩ => by
      let lam : ℂ := ((max M 0 + 1 : ℝ) : ℂ)
      obtain ⟨⟨φ, hφ, -⟩, -⟩ := exists_unique_picardSeq (hfa lam)
      have hle := hM ⟨lam, ⟨φ, hφ, isElementaryAt_isLiouvilleAt (hpoly hQd lam φ hφ 4)⟩, rfl⟩
      rw [show ‖lam‖ = max M 0 + 1 from Complex.norm_of_nonneg (by positivity)] at hle
      linarith [le_max_left M 0], fun hnb => by
        by_contra; obtain ⟨R, -, hR⟩ := hlarge (by omega)
        refine hnb ⟨R, ?_⟩; rintro _ ⟨lam, ⟨φ, hφ, h4⟩, rfl⟩
        exact le_of_not_gt fun hg => (hR lam hg φ hφ).1 h4⟩, hlarge, ?_⟩
  intro lam φ hφ k hk
  let v := 1 + lam
  have hφ1 : φ 1 =ᶠ[𝓝 0] (v * ·) := eventuallyEq_of_hasDerivAt_eq
    ((hφ.2 0).1.trans (by simp)) (hφ.2 0).2
    (hφ.1.mono fun t ht => by simpa [v, ht] using (hasDerivAt_id t).const_mul v)
  have hφ2 : φ 2 =ᶠ[𝓝 0] fun t => lam * t + t / (1 - v * t) := eventuallyEq_of_hasDerivAt_eq
    ((hφ.2 1).1.trans (by simp)) (hφ.2 1).2 <| by
      filter_upwards [hφ1, (continuous_const.sub (continuous_const.mul
        continuous_id)).continuousAt.eventually_ne
          (by simp : (1 : ℂ) - v * 0 ≠ 0)] with t ht h1t
      exact (((hasDerivAt_id t).const_mul lam).fun_add ((hasDerivAt_id t).div
        ((hasDerivAt_const t (1 : ℂ)).sub ((hasDerivAt_id t).const_mul v)) h1t)).congr_deriv
        (by have ht' : φ 1 t = v * t := ht
            have h1t' : 1 - v * t ≠ 0 := h1t
            rw [ht', inv_pow]; dsimp [v]; field_simp [h1t']; ring)
  let B₂ : ℂ[X] := 1 - C v * X; let Qs : ℂ[X] := (B₂ - (C lam * X * B₂ + X)) ^ 2
  have hQs0 : eval (0 : ℂ) Qs ≠ 0 := by simp [Qs, B₂]
  obtain ⟨Ar, Br, cr, hBr0, -, hAr0, hhdr, -⟩ := rat_integral_decomp (B₂ ^ 2 + C lam * Qs) Qs hQs0
  have hφ3 : φ 3 =ᶠ[𝓝 0] fun x => eval x Ar / eval x Br +
      ∑ p ∈ Qs.roots.toFinset, cr p * log (1 - x / p) :=
    eventuallyEq_of_hasDerivAt_eq ((hφ.2 2).1.trans (by simp [hAr0])) (hφ.2 2).2 <| by
      filter_upwards [hhdr, hφ2, B₂.continuous.continuousAt.eventually_ne
        (show eval (0 : ℂ) B₂ ≠ 0 by simp [B₂]),
        Qs.continuous.continuousAt.eventually_ne hQs0] with t hd ht hBt hQt
      refine hd.congr_deriv ?_; rw [ht]
      simp only [Qs, B₂, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_C, eval_X,
        inv_pow] at hBt hQt ⊢
      have hBt' : 1 - v * t ≠ 0 := hBt
      set g : ℂ := 1 - (lam * t + t / (1 - v * t))
      have hfac : 1 - v * t - (lam * t * (1 - v * t) + t) = (1 - v * t) * g := by
        dsimp only [g]; field_simp [hBt']
      have h1g : g ≠ 0 := fun h0 => hQt (by rw [hfac, h0, mul_zero, zero_pow two_ne_zero])
      rw [hfac, mul_pow]; field_simp [hBt', h1g]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · exact (IsElementaryAt.const 0 0).congr hφ.1.symm
  · exact ((IsElementaryAt.const v 0).mul (IsElementaryAt.id 0)).congr hφ1.symm
  · exact (((IsElementaryAt.const lam 0).mul (IsElementaryAt.id 0)).add ((IsElementaryAt.id 0).div
      ((IsElementaryAt.const 1 0).sub ((IsElementaryAt.const v 0).mul (IsElementaryAt.id 0)))
      (by simp))).congr hφ2.symm
  · exact (((IsElementaryAt.poly Ar 0).div (IsElementaryAt.poly Br 0) hBr0).add
      (IsElementaryAt.finset_sum _ _ 0 fun _ _ =>
        (IsElementaryAt.const _ 0).mul IsElementaryAt.log_one_sub_div)).congr hφ3.symm

end Mathoverflow484201

end
