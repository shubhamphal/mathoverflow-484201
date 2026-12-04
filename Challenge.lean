module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic


@[expose] public section
set_option maxSynthPendingDepth 3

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

/-- Every elementary differential tower satisfies `K ≤ L`. -/
lemma isElemTower_le {Ω : Type*} [Field Ω] {D : Ω → Ω} {K L : Subfield Ω}
    (h : IsElemTower D K L) : K ≤ L := by
  sorry

/-- Both endpoints of `IsElemTower D K L` are closed under `D`. -/
lemma isElemTower_diffSubfield {Ω : Type*} [Field Ω] {D : Ω → Ω} (hD : IsFieldDeriv D)
    {K L : Subfield Ω} (h : IsElemTower D K L) : IsDiffSubfield D K ∧ IsDiffSubfield D L := by
  sorry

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
  sorry

/-- Liouville's theorem on elementary integrals in characteristic zero. -/
theorem liouville_theorem {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K L : Subfield Ω} (htower : IsElemTower D K L)
    {g y : Ω} (hg : g ∈ K) (hy : y ∈ L) (hgy : D y = g) :
    ∃ (v₀ : Ω) (m : ℕ) (c v : Fin m → Ω),
      v₀ ∈ K ∧ (∀ i, c i ∈ K ∧ D (c i) = 0) ∧ (∀ i, v i ∈ K ∧ v i ≠ 0) ∧
      g = D v₀ + ∑ i : Fin m, c i * (D (v i) / v i) := by
  sorry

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
    AnalyticAt ℂ g z₀ := by
  sorry

/-- Every two-variable elementary germ is analytic at `p₀`. -/
lemma IsElementary2At.analyticAt {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} (hf : IsElementary2At f p₀) :
    AnalyticAt ℂ f p₀ := by
  sorry

/-- Direct elementary germs at `0` satisfy `IsElementaryAnalytic`. -/
lemma IsElementaryAt.isElementaryAnalytic {g : ℂ → ℂ} (hg : IsElementaryAt g 0) :
    IsElementaryAnalytic g := by
  sorry

/-- Direct elementary germs at `(0, 0)` satisfy `IsElementary2Analytic`. -/
lemma IsElementary2At.isElementary2Analytic {f : ℂ × ℂ → ℂ} (hf : IsElementary2At f (0, 0)) :
    IsElementary2Analytic f := by
  sorry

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

/-- Image of an analytic germ `g` at `z₀` in `MeroGerm z₀` (else `0`). -/
noncomputable def toMero (z₀ : ℂ) (g : ℂ → ℂ) : MeroGerm z₀ :=
  open scoped Classical in
  if hg : AnalyticAt ℂ g z₀ then
    algebraMap (holGermSubring z₀) (MeroGerm z₀) ⟨(g : Filter.Germ (𝓝 z₀) ℂ), g, hg, rfl⟩
  else 0

/-- Differentiation on the holomorphic stalk `holGermSubring z₀`. -/
noncomputable def holDeriv (z₀ : ℂ) (x : holGermSubring z₀) : holGermSubring z₀ :=
  let g := x.2.choose
  let hg := x.2.choose_spec.1
  ⟨(deriv g : Filter.Germ (𝓝 z₀) ℂ), deriv g, hg.deriv, rfl⟩

/-- Differentiation on the meromorphic stalk field `MeroGerm z₀`. -/
noncomputable def meroDeriv (z₀ : ℂ) (r : MeroGerm z₀) : MeroGerm z₀ :=
  let pair := (IsLocalization.mk'_surjective (nonZeroDivisors (holGermSubring z₀)) r).choose
  let ι := algebraMap (holGermSubring z₀) (MeroGerm z₀)
  (ι (holDeriv z₀ pair.1) * ι pair.2.1 - ι pair.1 * ι (holDeriv z₀ pair.2.1)) / (ι pair.2.1) ^ 2

/-- `meroDeriv z₀` is a field derivation on `MeroGerm z₀`. -/
lemma meroDeriv_isFieldDeriv (z₀ : ℂ) : IsFieldDeriv (meroDeriv z₀) := by
  sorry

/-- Elements of `MeroGerm z₀` with zero `meroDeriv` are constant germs. -/
lemma meroDeriv_eq_zero_iff (z₀ : ℂ) (r : MeroGerm z₀) :
    meroDeriv z₀ r = 0 ↔ ∃ c : ℂ, r = toMero z₀ (fun _ => c) := by
  sorry

/-- Rational germ subfield `ℂ(z) ≤ MeroGerm z₀`. -/
noncomputable def ratSubfield (z₀ : ℂ) : Subfield (MeroGerm z₀) :=
  Subfield.closure (Set.range (fun c : ℂ => toMero z₀ (fun _ => c)) ∪ {toMero z₀ (fun z => z)})

/-- `ratSubfield z₀` is closed under `meroDeriv z₀`. -/
lemma ratSubfield_isDiffSubfield (z₀ : ℂ) : IsDiffSubfield (meroDeriv z₀) (ratSubfield z₀) := by
  sorry

/-- Analytic germ at `z₀` lying in a Liouville tower over `ratSubfield z₀`. -/
def IsLiouvilleAt (g : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  AnalyticAt ℂ g z₀ ∧
    ∃ L : Subfield (MeroGerm z₀), IsElemTower (meroDeriv z₀) (ratSubfield z₀) L ∧ toMero z₀ g ∈ L

/-- Liouville-elementary germ at `0` via analytic continuation. -/
def IsLiouvilleElementary (g : ℂ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, h =ᶠ[𝓝 0] g ∧
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ h U ∧ ∃ z₁ ∈ U, IsLiouvilleAt h z₁

/-- Every `IsElementaryAt` germ satisfies `IsLiouvilleAt`. -/
theorem isElementaryAt_isLiouvilleAt {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsElementaryAt g z₀) :
    IsLiouvilleAt g z₀ := by
  sorry

/-- Every `IsElementaryAnalytic` germ is `IsLiouvilleElementary`. -/
theorem isElementaryAnalytic_isLiouville {g : ℂ → ℂ} (hg : IsElementaryAnalytic g) :
    IsLiouvilleElementary g := by
  sorry

/-- Every Picard iterate of an analytic germ is analytic and vanishes at `0`. -/
lemma picardSeq_analyticAt {f : ℂ × ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
    (hf : AnalyticAt ℂ f (0, 0)) (hφ : IsPicardSeq f φ) :
    ∀ k : ℕ, AnalyticAt ℂ (φ k) 0 ∧ φ k 0 = 0 := by
  sorry

/-- Existence and germ uniqueness of holomorphic Picard sequences. -/
theorem exists_unique_picardSeq {f : ℂ × ℂ → ℂ} (hf : AnalyticAt ℂ f (0, 0)) :
    (∃ φ : ℕ → ℂ → ℂ, IsPicardSeq f φ ∧ ∀ k : ℕ, AnalyticAt ℂ (φ k) 0 ∧ φ k 0 = 0) ∧
    (∀ {f₂ : ℂ × ℂ → ℂ} {φ ψ : ℕ → ℂ → ℂ}, f =ᶠ[𝓝 (0, 0)] f₂ → IsPicardSeq f φ → IsPicardSeq f₂ ψ →
      ∀ k : ℕ, φ k =ᶠ[𝓝 0] ψ k) := by
  sorry

/-- Non-elementarity persists for all `m ≥ n` in rational-in-`y` Picard sequences. -/
theorem picard_nonelementary_irreversible {f : ℂ × ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
    {dP dQ : ℕ} {a : Fin dP → ℂ → ℂ} {b : Fin dQ → ℂ → ℂ}
    (hf : AnalyticAt ℂ f (0, 0))
    (ha : ∀ i, IsLiouvilleAt (a i) 0) (hb : ∀ j, IsLiouvilleAt (b j) 0)
    (hQ0 : (∑ j : Fin dQ, b j 0 * (0 : ℂ) ^ (j : ℕ)) ≠ 0)
    (hrat : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), f p * (∑ j : Fin dQ, b j p.1 * p.2 ^ (j : ℕ)) =
        ∑ i : Fin dP, a i p.1 * p.2 ^ (i : ℕ))
    (hφ : IsPicardSeq f φ) {n : ℕ} (hn : ¬ IsLiouvilleAt (φ n) 0) :
    ∀ m : ℕ, n ≤ m → ¬ IsLiouvilleAt (φ m) 0 ∧ ¬ IsElementaryAt (φ m) 0 := by
  sorry

/-- Non-Liouville-elementarity persists in non-degenerate linear Picard sequences. -/
lemma picard_linear_nonelementary_irreversible {a b : ℂ → ℂ} {F : Finset ℂ}
    (h0F : (0 : ℂ) ∉ F)
    (ha : ∀ z : ℂ, z ∉ F → IsLiouvilleAt a z)
    (hb : ∀ z : ℂ, z ∉ F → IsLiouvilleAt b z)
    (hb_ne : ∃ z₀ : ℂ, z₀ ∉ F ∧ b z₀ ≠ 0)
    {φ : ℕ → ℂ → ℂ} (hφ : IsPicardSeq (fun p => a p.1 + b p.1 * p.2) φ)
    {n : ℕ} (hn : ¬ IsLiouvilleElementary (φ n)) :
    ∀ m : ℕ, n ≤ m → ¬ IsLiouvilleElementary (φ m) := by
  sorry

/-- For every `n ≥ 1`, an entire ODE has elementary polynomial iterates for `k < n` only. -/
theorem question2_polynomial_prefix_irreversible {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : ℂ × ℂ → ℂ) (φ : ℕ → ℂ → ℂ),
      IsElementary2At f (0, 0) ∧ IsElementary2Analytic f ∧ IsPicardSeq f φ ∧
      (∀ k < n, IsElementaryAt (φ k) 0 ∧ IsElementaryAnalytic (φ k)) ∧
      ¬ IsLiouvilleElementary (φ n) ∧ ¬ IsElementaryAnalytic (φ n) ∧
      (∀ m ≥ n, ¬ IsLiouvilleAt (φ m) 0 ∧ ¬ IsElementaryAt (φ m) 0) := by
  sorry

/-- Complete answer to MathOverflow 484201 Question 2: failure index `n` occurs iff `1 ≤ n`. -/
theorem mathoverflow_484201_question2 :
    ∀ n : ℕ,
      (∃ (f : ℂ × ℂ → ℂ) (φ : ℕ → ℂ → ℂ),
        IsElementary2Analytic f ∧ IsPicardSeq f φ ∧
        (∀ k < n, IsElementaryAnalytic (φ k)) ∧
        ¬ IsElementaryAnalytic (φ n)) ↔ 1 ≤ n := by
  sorry

/-- Constant-linear realization of every Picard failure index `n ≥ 1` with irreversibility. -/
theorem question2_constant_linear_family {n : ℕ} (hn : 1 ≤ n) :
    ∃ (a : ℂ → ℂ) (φ : ℕ → ℂ → ℂ),
      IsElementaryAt a 0 ∧ IsPicardSeq (fun p => a p.1 + p.2) φ ∧
      (∀ k < n, IsElementaryAt (φ k) 0 ∧ IsElementaryAnalytic (φ k)) ∧
      (∀ m ≥ n, ¬ IsLiouvilleElementary (φ m) ∧ ¬ IsElementaryAnalytic (φ m)) := by
  sorry

/-- Autonomous ODEs have elementary `φ_0, φ_1`, and `y' = exp(y^2)` fails at sharp index `2`. -/
theorem autonomous_threshold_two :
    (∀ (g : ℂ → ℂ) (φ : ℕ → ℂ → ℂ), AnalyticAt ℂ g 0 →
      IsPicardSeq (fun p => g p.2) φ → IsElementaryAt (φ 0) 0 ∧ IsElementaryAt (φ 1) 0) ∧
    (∃ φ : ℕ → ℂ → ℂ, IsPicardSeq (fun p => exp (p.2 ^ 2)) φ ∧
      IsElementaryAt (φ 0) 0 ∧ IsElementaryAt (φ 1) 0 ∧
      ¬ IsLiouvilleElementary (φ 2) ∧ ¬ IsElementaryAnalytic (φ 2)) := by
  sorry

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
  sorry

/-- Every nondegenerate autonomous affine trigonometric ODE has Picard failure index `3`. -/
theorem affine_trig_failure_three {c₀ a b ω : ℂ} (hω : ω ≠ 0) (hab : a ^ 2 + b ^ 2 ≠ 0)
    (hv : c₀ + a ≠ 0) {φ : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq (fun p => c₀ + a * cos (ω * p.2) + b * sin (ω * p.2)) φ) :
    (∀ k < 3, IsElementaryAt (φ k) 0) ∧
      ¬ IsLiouvilleElementary (φ 3) ∧ ¬ IsElementaryAnalytic (φ 3) := by
  sorry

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
  sorry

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
  sorry

/-- Every Picard iterate of `y' = P(t)/Q(t) + b(t)y` (`Q(0) ≠ 0`, `b ∈ ℂ[t]`) is elementary. -/
theorem linear_rational_poly_hom_elementary (P Q b : ℂ[X]) (hQ0 : eval (0 : ℂ) Q ≠ 0)
    {φ : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq (fun p => eval p.1 P / eval p.1 Q + eval p.1 b * p.2) φ) :
    ∀ k : ℕ, IsElementaryAt (φ k) 0 := by
  sorry

/-- Every Picard iterate of single-pole `y' = (A(t) + B(t)y)/(t - p)^N` (`p ≠ 0`) is elementary. -/
theorem linear_single_pole_elementary (A B : ℂ[X]) {p : ℂ} (hp : p ≠ 0) (N : ℕ)
    {φ : ℕ → ℂ → ℂ}
    (hφ : IsPicardSeq
      (fun q => eval q.1 A / (q.1 - p) ^ N + (eval q.1 B / (q.1 - p) ^ N) * q.2) φ) :
    ∀ k : ℕ, IsElementaryAt (φ k) 0 := by
  sorry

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
  sorry

/-- For every `n ≥ 3`, some `a ∈ ℚ[t]` gives `y' = a(t) + (2t/(t^2 - 1))y` failure index `n`. -/
theorem linear_two_pole_rational_threshold :
    ∀ n : ℕ, 3 ≤ n →
      ∃ (a : ℚ[X]) (φ : ℕ → ℂ → ℂ),
        IsPicardSeq
          (fun p => eval p.1 (a.map (algebraMap ℚ ℂ)) + (2 * p.1 / (p.1 ^ 2 - 1)) * p.2) φ ∧
        (∀ k < n, IsElementaryAt (φ k) 0) ∧
        (∀ m : ℕ, n ≤ m → ¬ IsLiouvilleElementary (φ m)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Mathoverflow484201

end
