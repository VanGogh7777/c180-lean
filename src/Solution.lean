/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import C180Generic.Readout

public section
noncomputable section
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
  exact C180.Generic.actual_projected_jet_bank_inverse hd K S s

end C180ProjectedJetReview
