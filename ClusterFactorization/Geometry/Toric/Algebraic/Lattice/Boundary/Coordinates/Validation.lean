/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.FromCyclic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Basic

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Identities
import Mathlib.Data.List.GetD

/-! # Validation of the challenge's original target-pair conditions -/

public section

namespace QPainleveChallenge.Toric

open ClusterFactorization ClusterFactorization.Boundary Matrix

variable {r : ℕ} [NeZero r] {u : ZMod r → ℤ × ℤ}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : I → ZMod r} {c : List (ZMod r)}

/-- The original challenge hypotheses identify the standard checked coordinates,
with their ordered boundary and the original intersection form. -/
theorem IsTargetPair.validatedCoordinates (h : IsTargetPair u ρ c) (hu : IsSmoothCompleteFan u)
    (hc : IsContraction u ρ c) {k : ℕ} (e : Fin k ≃ I) :
    let p := hc.toPresentation hu e
    ∃ data : CoordinateData, data.shape = p ∧ p.coordinates = .ok data ∧
      ∃ F : pic u ρ hu c ≃ₗ[ℤ] (Fin 10 → ℤ),
        (∀ x y, picForm u ρ hu c x y = data.contracted.gram.toBilin' (F x) (F y)) ∧
        ∀ i : Fin data.shape.n,
          F (boundary u ρ hu hc (i.val : ZMod (remaining c).length)) = data.boundary i := by
  let p := hc.toPresentation hu e
  let a := hc.auxiliaryEquiv hu e
  let A : V (r := r) I →ₗ[ℤ] p.LatticeCoordinates := a.toLinearMap.comp (relations u I).mkQ
  let index := finCongr (hc.toPresentation_n hu e)
  let D := finalBoundary u ρ c
  have form (x y : V (r := r) I) :
      (p.fan.gram p.labels.size).toBilin' (A x) (A y) = form₀ u I x y := by
    have eq := hc.auxiliaryEquiv_pairing hu e (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
    rw [picBlowupForm_mk_mk] at eq
    exact eq.symm
  obtain ⟨d, s, checked, boundaries, exceptions, offDiagonal⟩ := hc.coordinates hu e
  have exc : s.exceptional.map Prod.snd = ((contractedClasses u ρ c).map
      (fun C => a (Submodule.Quotient.mk C))).reverse := exceptions
  let b := s.boundaryAt
  let δ := ∑ j, b j
  have ordered : List.ofFn (s.embedding ∘ b) = (remaining c).map (A ∘ D) :=
    (Boundary.coordinates_boundaryClasses_eq_ofFn checked).symm.trans boundaries
  have entry (i : Fin p.n) :
      s.embedding (b i) = A (D (remaining c)[index i]) := by
    have hi : i.val < (List.ofFn (s.embedding ∘ b)).length := by
      rw [List.length_ofFn]
      exact i.isLt
    have lookup := getElem_congr ordered (i := i.val) rfl hi
    simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply] at lookup
    exact lookup
  have Embδ : s.embedding δ = A (delta u ρ c) := by
    have sum := congrArg List.sum ordered
    rw [List.sum_ofFn] at sum
    rw [delta_eq_sum]
    change s.embedding (∑ j, b j) = A (((remaining c).map D).sum)
    rw [map_sum, map_list_sum, List.map_map]
    exact sum
  have isotropic : s.gram.toBilin' δ δ = 0 := by
    rw [← s.pairing, Embδ, form]
    exact h.sq_delta
  have boundaryPair (i : Fin p.n) : s.gram.toBilin' δ (b i) = 0 := by
    rw [← s.pairing, Embδ, entry, form]
    exact IsTargetPair.pairing_boundary_eq_zero u ρ h (List.getElem_mem (index i).isLt)
  have primitive : Finset.univ.gcd (fun i => (δ i).natAbs) = 1 := by
    obtain ⟨x, hx⟩ := h.primitive
    have one : s.gram.toBilin' δ (s.projection (A x)) = 1 := by
      rw [s.pairing_isSymm.eq, ← s.projection_pairing, Embδ]
      have symmetric := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
      rw [symmetric.eq, form]
      exact hx
    exact s.boundary_sum_primitive_of_pairing_one _ one
  have cycles : ∀ i j, s.gram.toBilin' (b i) (b j) = cyclePairing p.n i j := by
    apply cyclePairing_eq_of_offDiagonal
    · intro i j different
      rw [← s.pairing, entry, entry, form]
      have pairing := offDiagonal (index i) (index j) (fun eq => different (index.injective eq))
      exact pairing.trans (cyclePairing_cast (hc.toPresentation_n hu e) i j)
    · intro j
      simpa only [δ, map_sum, LinearMap.sum_apply] using boundaryPair j
  have rank := coordinates_rank_eq_ten checked isotropic
  subst d
  let data : CoordinateData :=
    ⟨p, s, b, Boundary.coordinates_boundary_eq checked, δ, rfl, primitive, cycles,
      coordinates_identities checked, checked⟩
  refine ⟨data, rfl, data.coordinates_eq, hc.picEquiv hu e s exc, hc.picEquiv_pairing hu e s, ?_⟩
  intro i
  rw [hc.picEquiv_apply]
  have original : (boundary u ρ hu hc (i.val : ZMod (remaining c).length) : PicBlowup u I) =
      Submodule.Quotient.mk (D (remaining c)[index i]) := by
    rw [boundary_coe]
    change Submodule.Quotient.mk (D ((remaining c).getD (i.val : ZMod (remaining c).length).val 0)) = _
    have hi : i.val < (remaining c).length := (index i).isLt
    rw [ZMod.val_natCast_of_lt hi, List.getD_eq_getElem _ _ hi]
    rfl
  change s.projection (a (boundary u ρ hu hc (i.val : ZMod (remaining c).length))) = b i
  rw [original]
  change s.projection (A (D (remaining c)[index i])) = b i
  rw [← entry, s.project_embed]

end QPainleveChallenge.Toric
