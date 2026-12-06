/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The original observable definitions only. No readout, inverse, or reference design theorem enters this module. -/
@[expose] public section
noncomputable section

namespace C180.Anchor
open Set Finset Submodule
open scoped BigOperators

abbrev Space (d : ℕ) := Fin d → ℝ

abbrev Lattice (d : ℕ) := Fin d → ℤ

def physical {d : ℕ} (h : Lattice d) : Space d := fun i => h i

def ray {d : ℕ} (h : Lattice d) : Submodule ℝ (Space d) :=
  Submodule.span ℝ ({physical h} : Set (Space d))

def selectedPlane {d : ℕ} (h a : Lattice d) : Submodule ℝ (Space d) :=
  Submodule.span ℝ ({physical a,physical h} : Set (Space d))

def rayFiber {d : ℕ} (S : Finset (Lattice d)) (P : Submodule ℝ (Space d)) : Finset (Lattice d) :=
  by classical exact S.filter (fun h=>ray h=P)

def maxRayMultiplicity {d : ℕ} (S : Finset (Lattice d)) : ℕ :=
  S.sup (fun h=>(rayFiber S (ray h)).card)

end C180.Anchor

namespace C180.Bank
open Finset MeasureTheory AddMonoidAlgebra Complex
open scoped ComplexConjugate
/-- The fixed period-one torus carries the standard positive-period instance. -/
local instance periodOnePositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev FourierPoly (G : Type*) := AddMonoidAlgebra ℂ G

def tone {G : Type*} [Neg G] (k : G) (a : ℂ) : FourierPoly G :=
  single k a + single (-k) (conj a)

abbrev Torus (ι : Type*) := ι → AddCircle (1:ℝ)

abbrev Lattice (ι : Type*) := ι → ℤ

def haar (ι : Type*) [Fintype ι] : Measure (Torus ι) :=
  Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ))))

instance torusProbability (ι : Type*) [Fintype ι] : IsProbabilityMeasure (haar ι) := by
  unfold haar
  infer_instance

def monomial {ι : Type*} [Fintype ι] (k : Lattice ι) : C(Torus ι, ℂ) :=
  ⟨fun x => ∏ j, fourier (k j) (x j),
    continuous_finsetProd _ (fun j _ => (fourier (k j)).continuous.comp (continuous_apply j))⟩

def monomialHom {ι : Type*} [Fintype ι] :
    Multiplicative (Lattice ι) →* C(Torus ι, ℂ) where
  toFun k := monomial k.toAdd
  map_one' := by ext x; simp [monomial]
  map_mul' a b := by
    ext x
    change (∏ i : ι, fourier (a.toAdd i + b.toAdd i) (x i)) =
      (∏ i : ι, fourier (a.toAdd i) (x i)) * ∏ i : ι, fourier (b.toAdd i) (x i)
    simp only [fourier_add,Finset.prod_mul_distrib]

def physical {G ι : Type*} [AddMonoid G] [Fintype ι] (L : G →+ Lattice ι) :
    FourierPoly G →ₐ[ℂ] C(Torus ι, ℂ) :=
  AddMonoidAlgebra.lift ℂ _ _ (monomialHom.comp L.toMultiplicative)

def average {ι : Type*} [Fintype ι] : C(Torus ι, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x ∂haar ι
  map_add' f g := integral_add
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' a f := integral_smul a f

end C180.Bank

namespace C180.Generic
open Finset AddMonoidAlgebra Complex Submodule
open scoped ComplexConjugate Classical
open C180.Anchor
open C180.Bank hiding Lattice physical

def signedLabels {d : ℕ} (S : Finset (Lattice d)) : Prop :=
  (0:Lattice d)∉S ∧ ∀ k∈S,-k∉S

def mask {d : ℕ} (S R : Finset (Lattice d)) (z : S→ℂ) (c : R→ℂ)
    (E : Submodule ℝ (Space d)) : FourierPoly (Lattice d) :=
  (∑ s ∈ Finset.univ.filter (fun k : S => physical k.val∈E), tone s.val (z s)) +
  ∑ r ∈ Finset.univ.filter (fun k : R => physical k.val∈E), tone r.val (c r)

def torusMultiplier {d : ℕ} :
    FourierPoly (Lattice d) →ₐ[ℂ] C(Torus (Fin d),ℂ) :=
  C180.Bank.physical (AddMonoidHom.id (Lattice d))

def derivWeight {d : ℕ} (j : Fin d) (k : Lattice d) : ℂ :=
  2*(Real.pi:ℂ)*Complex.I*(k j:ℂ)

def derivativePoly {d : ℕ} (j : Fin d) :
    FourierPoly (Lattice d)→ₗ[ℂ] FourierPoly (Lattice d) :=
  (Finsupp.linearCombination ℂ (fun k : Lattice d=>single k (derivWeight j k))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

def crossGradient {d : ℕ} (K : Fin d→Fin d→ℝ) (P Q : FourierPoly (Lattice d)) : ℂ :=
  ∑ i,∑ j,(K i j:ℂ)*average (torusMultiplier (derivativePoly i P)*
    torusMultiplier (derivativePoly j Q))

def cubeAvg {d : ℕ} (P : FourierPoly (Lattice d)) : ℂ :=
  average ((torusMultiplier P)^3)

def centeredJ3 {d : ℕ} (K : Fin d→Fin d→ℝ) (P : FourierPoly (Lattice d)) : ℂ :=
  -cubeAvg P/6-crossGradient K P P/12

def referenceCoeff {d : ℕ} {R : Finset (Lattice d)} (p : Lattice d→Bool) (g : R→ℝ) (r : R) : ℂ :=
  (g r:ℂ)*(if p r.val then Complex.I else 1)

def powerAvg {d : ℕ} (P : FourierPoly (Lattice d)) : ℂ :=
  average ((torusMultiplier P)^2)

def rowSpaces {d : ℕ} (h a : Lattice d) : Finset (Submodule ℝ (Space d)) :=
  {selectedPlane h a,ray h,ray a,ray (a+h)}

end C180.Generic

/-! The sole comparison target below is Theorem 1's projected-data inverse. -/
namespace C180ProjectedJetReview
open C180.Anchor C180.Generic

theorem actual_projected_jet_bank_inverse {d : ℕ} (hd : 3≤d)
    (K : Fin d→Fin d→ℝ) (S : Finset (Lattice d)) (s : signedLabels S) :
    ∃ (R : Finset (Lattice d)) (a : S→Bool→Lattice d) (p : Lattice d→Bool),
      R.card=2*S.card+2*maxRayMultiplicity S ∧
      (∀ h,a h false≠a h true) ∧
      (∀ h q E,E∈rowSpaces h.val (a h q) → E<⊤) ∧
      ∀ (z w : S→ℂ) (g g' : R→ℝ), (∀ r,0<g r) → (∀ r,0<g' r) →
        (∀ r : R,powerAvg (mask S R z (referenceCoeff p g) (ray r.val)) =
          powerAvg (mask S R w (referenceCoeff p g') (ray r.val))) →
        (∀ h q E,E∈rowSpaces h.val (a h q) → centeredJ3 K (mask S R z (referenceCoeff p g) E)=
          centeredJ3 K (mask S R w (referenceCoeff p g') E)) →
        z=w ∧ g=g' := by
  sorry

end C180ProjectedJetReview
