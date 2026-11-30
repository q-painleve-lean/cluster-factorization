/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Refinement
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing

/-! # Interpolation at the interior labels of a toric presentation -/

public section

namespace ClusterFactorization.Descent

private def restrictCoefficients {I : Type*} (allowed : Finset I) :
    (I → ℚ) →ₗ[ℚ] (allowed → ℚ) :=
  LinearMap.pi fun i => LinearMap.proj i.val

private def labelPoint {r : ℕ} (i : Fin r) : ℚ := (i.val : ℚ) + 1

private theorem labelPoint_injective (r : ℕ) : Function.Injective (@labelPoint r) := by
  intro i j h
  apply Fin.ext
  exact_mod_cast add_right_cancel h

private theorem labelPoint_ne_zero {r : ℕ} (i : Fin r) : labelPoint i ≠ 0 := by
  have hn : (0 : ℚ) ≤ i.val := by positivity
  exact ne_of_gt (show 0 < labelPoint i from add_pos_of_nonneg_of_pos hn zero_lt_one)

private noncomputable def labelJets (p : PresentationShape) (a : Fin p.fan.rays.size → ℤ)
    (d : ℕ) (orders : Fin p.labels.size → ℕ) (i : Fin p.labels.size) :
    (MonomialIndex d → ℚ) →ₗ[ℚ] (JetIndex (orders i) → ℚ) :=
  let u := p.labels[i]
  let prev := (finRotate p.fan.rays.size).symm u
  let support := admittedMonomials p.fan a d
  (chartJets (fun z : support => normalExponent (a u) p.fan.rays[u] (planeExponent z.val))
    (fun z => tangentExponent (a prev) p.fan.rays[prev] (planeExponent z.val))
    (labelPoint i) (orders i)).comp (restrictCoefficients support)

private theorem exists_support_minimum {I : Type*} [Fintype I] (c : I → ℚ)
    (nonzero : ∃ i, c i ≠ 0) (e : I → ℕ) :
    ∃ b, (∃ i, c i ≠ 0 ∧ e i = b) ∧ ∀ i, c i ≠ 0 → b ≤ e i := by
  classical
  let exponents := (Finset.univ.filter (fun i => c i ≠ 0)).image e
  have hne : exponents.Nonempty := by
    obtain ⟨i, hi⟩ := nonzero
    exact ⟨e i, Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩⟩
  let b := exponents.min' hne
  obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp (Finset.min'_mem exponents hne)
  refine ⟨b, ⟨i, (Finset.mem_filter.mp hi).2, eq⟩, ?_⟩
  intro j hj
  exact Finset.min'_le exponents (e j) (Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩)

/-- Recover common boundary factors and label orders from interpolation. For each
ray the sum of the adjusted orders is bounded by the remaining toric intersection. -/
theorem exists_boundary_orders (p : PresentationShape) (a : Fin p.fan.rays.size → ℤ)
    (d : ℕ) (orders : Fin p.labels.size → ℕ)
    (budget : 2 * (Finset.univ \ admittedMonomials p.fan a d).card +
      ∑ i, orders i * (orders i + 1) < (d + 1) * (d + 2)) :
    ∃ b : Fin p.fan.rays.size → ℕ, ∃ t : Fin p.labels.size → ℕ,
      (∀ i, orders i ≤ b p.labels[i] + t i) ∧
      ∀ u : Fin p.fan.rays.size,
        let prev := (finRotate p.fan.rays.size).symm u
        let next := finRotate p.fan.rays.size u
        (↑(∑ i with p.labels[i] = u, t i) : ℤ) ≤
          (a prev - b prev) + (a next - b next) - p.fan.wallCoefficient u * (a u - b u) := by
  classical
  let support := admittedMonomials p.fan a d
  obtain ⟨c, hc, excluded, jets⟩ :=
    exists_interpolation_solution (Finset.univ \ support) orders (labelJets p a d orders) budget
  let supported : support → ℚ := fun i => c i.val
  have hnonzero : ∃ i : support, supported i ≠ 0 := by
    by_contra! h
    apply hc
    funext i
    by_cases hi : i ∈ support
    · exact h ⟨i, hi⟩
    · exact excluded i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
  let h (i : support) := planeExponent i.val
  have hinj : Function.Injective h := (planeExponent_injective d).comp Subtype.val_injective
  have admitted (i : support) (u : Fin p.fan.rays.size) :
      0 ≤ a u + rayDet (h i) p.fan.rays[u] := mem_admittedMonomials.mp i.property u
  have allMin (u : Fin p.fan.rays.size) := exists_support_minimum supported hnonzero
    (fun i => normalExponent (a u) p.fan.rays[u] (h i))
  choose b attains lower using allMin
  let t (i : Fin p.labels.size) := orders i - b p.labels[i]
  refine ⟨b, t, fun i => by dsimp [t]; omega, ?_⟩
  intro u
  dsimp only
  let prev := (finRotate p.fan.rays.size).symm u
  let next := finRotate p.fan.rays.size u
  let labels := {i : Fin p.labels.size // p.labels[i] = u}
  have left : rayDet p.fan.rays[prev] p.fan.rays[u] = 1 := by
    simpa only [prev, Equiv.apply_symm_apply] using p.fan.smoothCycle.det_succ prev
  have right : rayDet p.fan.rays[u] p.fan.rays[next] = 1 := p.fan.smoothCycle.det_succ u
  have bounds (v : Fin p.fan.rays.size) (i : support) (hci : supported i ≠ 0) :
      (b v : ℤ) ≤ a v + rayDet (h i) p.fan.rays[v] := by
    have hb := lower v i hci
    have hcast : (normalExponent (a v) p.fan.rays[v] (h i) : ℤ) =
        a v + rayDet (h i) p.fan.rays[v] := Int.toNat_of_nonneg (admitted i v)
    exact (Int.ofNat_le.mpr hb).trans_eq hcast
  have hjet (j : labels) : chartJets
      (fun i : support => normalExponent (a u) p.fan.rays[u] (h i))
      (fun i => tangentExponent (a prev) p.fan.rays[prev] (h i))
      (labelPoint j.val) (orders j.val) supported = 0 := by
    have hj := jets j.val
    simp only [labelJets, LinearMap.comp_apply, j.property] at hj
    exact hj
  have hle := chart_label_orders_le_wall p.fan.rays[prev] p.fan.rays[u] p.fan.rays[next]
    left right (a prev) (a u) (a next) h hinj (fun i => ⟨admitted i u, admitted i prev⟩)
    supported (b prev) (b u) (b next) (attains u) (bounds prev) (bounds next)
    (fun j : labels => labelPoint j.val)
    ((labelPoint_injective p.labels.size).comp Subtype.val_injective)
    (fun j => labelPoint_ne_zero j.val) (fun j => orders j.val) hjet
  have hsum : (∑ j : labels, (orders j.val - b u)) = ∑ i with p.labels[i] = u, t i := by
    calc
      _ = ∑ j : labels, t j.val := by
        apply Finset.sum_congr rfl
        intro j _
        change orders j.val - b u = orders j.val - b p.labels[j.val]
        rw [j.property]
      _ = _ := by
        simpa only [Finset.subtype_univ] using
          (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun i => p.labels[i] = u) t)
  rw [hsum] at hle
  exact hle

/-- Interpolation decomposes the represented class into one class pairing
nonnegatively with all boundary components and nonnegative boundary and label terms. -/
theorem exists_interpolation_decomposition (p : PresentationShape)
    (a : Fin p.fan.rays.size → ℤ) (d : ℕ) (m : Fin p.labels.size → ℤ)
    (budget : 2 * (Finset.univ \ admittedMonomials p.fan a d).card +
      ∑ i, (m i).toNat * ((m i).toNat + 1) < (d + 1) * (d + 2)) :
    ∃ (C : p.LatticeCoordinates) (b : Fin p.fan.rays.size → ℕ) (q : Fin p.labels.size → ℕ),
      p.fan.reduce p.labels.size (Sum.elim a (fun i => -m i)) =
        C + (∑ u, (b u : ℤ) • p.boundaryClass u) + ∑ i, (q i : ℤ) • p.exceptional i ∧
      ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' C (p.boundaryClass u) := by
  obtain ⟨b, t, required, bound⟩ := exists_boundary_orders p a d (fun i => (m i).toNat) budget
  let C := p.fan.reduce p.labels.size (Sum.elim (fun u => a u - (b u : ℤ)) (fun i => -(t i : ℤ)))
  let q (i : Fin p.labels.size) := ((b p.labels[i] : ℤ) + t i - m i).toNat
  have hq (i : Fin p.labels.size) : (q i : ℤ) = (b p.labels[i] : ℤ) + t i - m i := by
    have hi := required i
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨C, b, q, ?_, ?_⟩
  · simpa only [C, hq] using p.interpolation_decomposition a (fun u => (b u : ℤ)) m (fun i => (t i : ℤ))
  · intro u
    have symmetric := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
    rw [symmetric.eq C (p.boundaryClass u)]
    change 0 ≤ (p.fan.gram p.labels.size).toBilin' (p.boundaryClass u)
      (p.fan.reduce p.labels.size (Sum.elim (fun u => a u - (b u : ℤ)) (fun i => -(t i : ℤ))))
    rw [p.boundaryClass_pairing_reduce, Finset.sum_neg_distrib, ← Nat.cast_sum]
    exact sub_nonneg.mpr (bound u)

end ClusterFactorization.Descent
