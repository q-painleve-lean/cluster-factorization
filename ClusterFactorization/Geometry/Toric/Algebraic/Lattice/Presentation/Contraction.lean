/-
Copyright (c) 2026 The QPainleve contributors, The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors, The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.Pairing
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Presentation.Cyclic

import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # The challenge's contraction list and its projection in auxiliary coordinates

The original boundary, target-pair hypotheses and orthogonal lattice are defined
in the residue numbering. Its one-step projection agrees with the one in the
validated presentation's auxiliary coordinates.
-/

public section

noncomputable section

namespace QPainleveChallenge.Toric

variable {r : ℕ} [NeZero r] (u : ZMod r → ℤ × ℤ)

variable {I : Type} [Fintype I] [DecidableEq I] (ρ : I → ZMod r)

/-- The boundary component of the ray `j` on `Ŷ`: `e j - Σ_{ρ i = j} f i`. -/
def blowupBoundary (j : ZMod r) : V (r := r) I :=
  Sum.elim (Pi.single j 1) (fun i ↦ if ρ i = j then -1 else 0)

omit [NeZero r] [Fintype I] [DecidableEq I] in
@[simp] theorem blowupBoundary_inl (j k : ZMod r) :
    blowupBoundary ρ j (.inl k) = (Pi.single j 1 : ZMod r → ℤ) k :=
  (rfl)

omit [NeZero r] [Fintype I] [DecidableEq I] in
@[simp] theorem blowupBoundary_inr (j : ZMod r) (i : I) :
    blowupBoundary ρ j (.inr i) = if ρ i = j then -1 else 0 :=
  (rfl)

/-- Contract the component `j` of the boundary family `D`: each class `A` becomes
`A + (A · C) C`, with `C = D j`. -/
def contractStep (D : ZMod r → V (r := r) I) (j : ZMod r) : ZMod r → V (r := r) I :=
  fun k ↦ D k + form₀ u I (D k) (D j) • D j

theorem contractStep_apply (D : ZMod r → V (r := r) I) (j k : ZMod r) :
    contractStep u D j k = D k + form₀ u I (D k) (D j) • D j :=
  (rfl)

/-- Orthogonal projection off a contracted class adds the product of its two incidences. -/
theorem contractStep_pairing (hu : IsSmoothCompleteFan u)
    (D : ZMod r → V (r := r) I) (j k l : ZMod r) (square : form₀ u I (D j) (D j) = -1) :
    form₀ u I (contractStep u D j k) (contractStep u D j l) =
      form₀ u I (D k) (D l) + form₀ u I (D k) (D j) * form₀ u I (D l) (D j) := by
  have symmetric := (hu.form₀_isSymm (I := I)).eq (D j) (D l)
  simp only [contractStep, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, square, symmetric]
  ring

/-- Contract the components of `c` in order, starting from the family `D`. Returns the final
family and the classes of the contracted components at their turn. -/
def contract : List (ZMod r) → (ZMod r → V (r := r) I) → (ZMod r → V (r := r) I) × List (V (r := r) I)
  | [], D => (D, [])
  | j :: c, D =>
      let p := contract c (contractStep u D j)
      (p.1, D j :: p.2)

@[simp] theorem contract_nil (D : ZMod r → V (r := r) I) :
    contract u [] D = (D, []) :=
  (rfl)

theorem contract_cons (j : ZMod r) (c : List (ZMod r)) (D : ZMod r → V (r := r) I) :
    contract u (j :: c) D =
      ((contract u c (contractStep u D j)).1, D j :: (contract u c (contractStep u D j)).2) :=
  (rfl)

/-- The final boundary classes after the contractions `c`. -/
def finalBoundary (c : List (ZMod r)) : ZMod r → V (r := r) I :=
  (contract u c (blowupBoundary ρ)).1

/-- The classes of the contracted components. -/
def contractedClasses (c : List (ZMod r)) : List (V (r := r) I) :=
  (contract u c (blowupBoundary ρ)).2

theorem finalBoundary_eq (c : List (ZMod r)) :
    finalBoundary u ρ c = (contract u c (blowupBoundary ρ)).1 :=
  (rfl)

theorem contractedClasses_eq (c : List (ZMod r)) :
    contractedClasses u ρ c = (contract u c (blowupBoundary ρ)).2 :=
  (rfl)

/-- The components that remain, in counterclockwise order from `0`. -/
def remaining (c : List (ZMod r)) : List (ZMod r) :=
  ((List.finRange r).map fun k ↦ ((k : ℕ) : ZMod r)).filter (· ∉ c)

omit [NeZero r] in
theorem remaining_eq_filter (c : List (ZMod r)) :
    remaining c = ((List.finRange r).map (fun k : Fin r => ((k : ℕ) : ZMod r))).filter (· ∉ c) := by
  change (((List.finRange r).flatMap (fun k => [k.val])).map (fun k : ℕ => (k : ZMod r))).filter (· ∉ c) = _
  rw [← List.map_eq_flatMap, List.map_map]
  rfl

@[simp] theorem mem_remaining {c : List (ZMod r)} {j : ZMod r} :
    j ∈ remaining c ↔ j ∉ c := by
  have ray : j ∈ (List.finRange r).map (fun k : Fin r => ((k : ℕ) : ZMod r)) :=
    List.mem_map.mpr ⟨⟨j.val, j.val_lt⟩, List.mem_finRange _, ZMod.natCast_zmod_val j⟩
  simp [remaining_eq_filter, ray]

omit [NeZero r] in
theorem remaining_nodup (c : List (ZMod r)) : (remaining c).Nodup := by
  have injective : Function.Injective (fun k : Fin r => ((k : ℕ) : ZMod r)) := by
    intro i j h
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using congrArg ZMod.val h
  rw [remaining_eq_filter]
  exact ((List.nodup_finRange r).map injective).filter _

theorem remaining_length {c : List (ZMod r)} (hc : c.Nodup) :
    (remaining c).length + c.length = r := by
  have complement : (remaining c).toFinset = Finset.univ \ c.toFinset := by
    ext j
    simp
  have size := Finset.card_sdiff_add_card_eq_card (s := c.toFinset) (t := Finset.univ) (Finset.subset_univ _)
  rw [← complement, List.toFinset_card_of_nodup (remaining_nodup c),
    List.toFinset_card_of_nodup hc] at size
  simpa using size

/-- The contractions are valid: distinct components, each of square `-1` at its turn, and at
least one component remains. -/
structure IsContraction (c : List (ZMod r)) : Prop where
  nodup : c.Nodup
  length_lt : c.length < r
  sq : ∀ C ∈ contractedClasses u ρ c, form₀ u I C C = -1

variable {u ρ} in
theorem IsContraction.remaining_pos {c : List (ZMod r)} (hc : IsContraction u ρ c) :
    0 < (remaining c).length := by
  have := remaining_length hc.nodup
  have := hc.length_lt
  omega

variable {u ρ} in
/-- The first surviving residue in the original counterclockwise numbering. -/
def IsContraction.firstRemaining {c : List (ZMod r)} (hc : IsContraction u ρ c) : ZMod r :=
  (remaining c).head (List.length_pos_iff.mp hc.remaining_pos)

variable {u ρ} in
theorem IsContraction.head?_remaining {c : List (ZMod r)} (hc : IsContraction u ρ c) :
    (remaining c).head? = some hc.firstRemaining :=
  (List.head?_eq_some_head (List.length_pos_iff.mp hc.remaining_pos))

variable {u ρ} in
theorem IsContraction.firstRemaining_not_mem {c : List (ZMod r)} (hc : IsContraction u ρ c) :
    hc.firstRemaining ∉ c :=
  mem_remaining.mp (List.head_mem _)

/-- The total boundary class `δ` of `Y`, on `V`. -/
def delta (c : List (ZMod r)) : V (r := r) I :=
  ((remaining c).map (finalBoundary u ρ c)).sum

theorem delta_eq_sum (c : List (ZMod r)) :
    delta u ρ c = ((remaining c).map (finalBoundary u ρ c)).sum := (rfl)

/-- The target-pair conditions on `Y`: `δ` is primitive, nef and of square zero. `Pic(Y)` is
unimodular and `Pic(Ŷ)` is its orthogonal sum with the span of the contracted classes, so `δ` is
primitive in `Pic(Y)` if and only if `δ · x = 1` for some `x` in `Pic(Ŷ)`. -/
structure IsTargetPair (c : List (ZMod r)) : Prop where
  sq_delta : form₀ u I (delta u ρ c) (delta u ρ c) = 0
  nef : ∀ j ∈ remaining c, 0 ≤ form₀ u I (delta u ρ c) (finalBoundary u ρ c j)
  primitive : ∃ x, form₀ u I (delta u ρ c) x = 1

/-- A nef boundary sum of square zero is orthogonal to each remaining class. -/
theorem IsTargetPair.pairing_boundary_eq_zero {c : List (ZMod r)} (h : IsTargetPair u ρ c)
    {j : ZMod r} (hj : j ∈ remaining c) :
    form₀ u I (delta u ρ c) (finalBoundary u ρ c j) = 0 := by
  let B := form₀ u I (delta u ρ c)
  let pair := fun k => B (finalBoundary u ρ c k)
  have square : ((remaining c).map pair).sum = 0 := by
    have hsum : B (((remaining c).map (finalBoundary u ρ c)).sum) = 0 := h.sq_delta
    simpa only [map_list_sum, List.map_map, Function.comp_def, pair] using hsum
  have bound := List.single_le_sum (l := (remaining c).map pair)
    (by simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, pair, B] using h.nef)
    (pair j) (List.mem_map_of_mem hj)
  exact le_antisymm (square ▸ bound) (h.nef j hj)

/-- `Pic(Y)`: the classes of `Pic(Ŷ)` orthogonal to every contracted class. -/
def pic (hu : IsSmoothCompleteFan u) (c : List (ZMod r)) : Submodule ℤ (PicBlowup u I) :=
  ⨅ C ∈ contractedClasses u ρ c,
    LinearMap.ker ((picBlowupForm u hu).flip (Submodule.Quotient.mk C))

/-- Membership in the minimal lattice is orthogonality to each contracted class. -/
theorem mem_pic_iff (hu : IsSmoothCompleteFan u) {c : List (ZMod r)} (x : PicBlowup u I) :
    x ∈ pic u ρ hu c ↔
      ∀ C ∈ contractedClasses u ρ c, picBlowupForm u hu x (Submodule.Quotient.mk C) = 0 := by
  simp only [pic, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

/-- The intersection form on `Pic(Y)`. -/
def picForm (hu : IsSmoothCompleteFan u) (c : List (ZMod r)) :
    LinearMap.BilinForm ℤ (pic u ρ hu c) :=
  (picBlowupForm u hu).restrict (pic u ρ hu c)

theorem picForm_apply (hu : IsSmoothCompleteFan u) {c : List (ZMod r)}
    (x y : pic u ρ hu c) :
    picForm u ρ hu c x y = picBlowupForm u hu (x : PicBlowup u I) (y : PicBlowup u I) := (rfl)

/-- Contraction keeps every class orthogonal to a class `X` that they all were orthogonal to. -/
theorem contract_orthogonal (c : List (ZMod r)) (D : ZMod r → V (r := r) I) (X : V (r := r) I)
    (hD : ∀ k, form₀ u I (D k) X = 0) : ∀ k, form₀ u I ((contract u c D).1 k) X = 0 := by
  induction c generalizing D with
  | nil => exact hD
  | cons j c ih =>
    refine ih _ fun k ↦ ?_
    simp only [contractStep, LinearMap.map_add₂, LinearMap.map_smul₂, hD, smul_eq_mul, mul_zero,
      add_zero]

/-- After the contractions, every class is orthogonal to every contracted class. -/
theorem contract_orthogonal_contracted (c : List (ZMod r)) (D : ZMod r → V (r := r) I)
    (hsq : ∀ C ∈ (contract u c D).2, form₀ u I C C = -1) :
    ∀ C ∈ (contract u c D).2, ∀ k, form₀ u I ((contract u c D).1 k) C = 0 := by
  induction c generalizing D with
  | nil => simp [contract]
  | cons j c ih =>
    simp only [contract, List.mem_cons, forall_eq_or_imp] at hsq ⊢
    refine ⟨contract_orthogonal u c _ _ fun k ↦ ?_, ih _ hsq.2⟩
    simp only [contractStep, LinearMap.map_add₂, LinearMap.map_smul₂, hsq.1, smul_eq_mul]
    ring

theorem finalBoundary_mem_pic (hu : IsSmoothCompleteFan u) {c : List (ZMod r)}
    (hc : IsContraction u ρ c) (j : ZMod r) :
    Submodule.Quotient.mk (finalBoundary u ρ c j) ∈ pic u ρ hu c := by
  apply (mem_pic_iff u ρ hu _).mpr
  intro C hC
  rw [picBlowupForm_mk_mk]
  exact contract_orthogonal_contracted u c _ hc.sq C hC j

/-- The boundary of `Y`, its components in counterclockwise order. -/
def boundary (hu : IsSmoothCompleteFan u) {c : List (ZMod r)} (hc : IsContraction u ρ c)
    (j : ZMod (remaining (r := r) c).length) : pic u ρ hu c :=
  ⟨_, finalBoundary_mem_pic u ρ hu hc ((remaining c).getD j.val 0)⟩

theorem boundary_coe (hu : IsSmoothCompleteFan u) {c : List (ZMod r)} (hc : IsContraction u ρ c)
    (j : ZMod (remaining (r := r) c).length) :
    (boundary u ρ hu hc j : PicBlowup u I) =
      Submodule.Quotient.mk (finalBoundary u ρ c ((remaining c).getD j.val 0)) := (rfl)

/-- The original boundary update in the auxiliary integer coordinates. -/
theorem IsSmoothCompleteFan.contractStep_coordinates {u : ZMod r → ℤ × ℤ}
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I)
    (D : ZMod r → V (r := r) I) (j k : ZMod r) :
    let R := (hu.toFan.reduce n).comp (hu.generators e).toLinearMap
    let B := (hu.toFan.gram n).toBilin'
    R (contractStep u D j k) = R (D k) + B (R (D k)) (R (D j)) • R (D j) := by
  dsimp only
  rw [contractStep, map_add, map_smul, hu.form₀_coordinates e]
  rfl

open ClusterFactorization.Boundary in
variable {u} in
/-- A contraction with square minus one preserves the cyclic adjacency rule on
the surviving components, including when just one or two components remain. -/
theorem contractStep_cyclePairing (hu : IsSmoothCompleteFan u) {n : ℕ}
    (D : ZMod r → V (r := r) I) (name : Fin (n + 1) ↪ ZMod r) (edge : Fin n)
    (square : form₀ u I (D (name edge.succ)) (D (name edge.succ)) = -1)
    (incidence : ∀ i j : Fin (n + 1), i ≠ j →
      form₀ u I (D (name i)) (D (name j)) = cyclePairing (n + 1) i j)
    {i j : Fin n} (different : i ≠ j) :
    form₀ u I (contractStep u D (name edge.succ) (name (edge.succ.succAbove i)))
      (contractStep u D (name edge.succ) (name (edge.succ.succAbove j))) =
      cyclePairing n i j := by
  rw [contractStep_pairing u hu _ _ _ _ square,
    incidence _ _ (fun same => different (Fin.succAbove_right_inj.mp same)),
    incidence _ _ (Fin.succAbove_ne _ _), incidence _ _ (Fin.succAbove_ne _ _)]
  exact cyclePairing_subdivide_lift_ne edge different

end QPainleveChallenge.Toric
