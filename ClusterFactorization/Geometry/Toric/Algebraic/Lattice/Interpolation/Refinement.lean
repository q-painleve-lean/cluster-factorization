/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.MvPolynomial.Fin.Two.Interpolation
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Jets
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Path

/-! # Corner conditions for finite toric interpolation -/

public section

namespace ClusterFactorization.Descent

/-- Monomials of plane degree at most `d` in determinant coordinates. -/
@[expose] def planeExponent {d : ℕ} (i : MonomialIndex d) : ℤ × ℤ :=
  ((i.1.val : ℤ), -(i.2.val : ℤ))

theorem planeExponent_injective (d : ℕ) : Function.Injective (@planeExponent d) := by
  rintro ⟨u, v⟩ ⟨s, t⟩ h
  have huv := congrArg Prod.fst h
  change (u.val : ℤ) = (s.val : ℤ) at huv
  have eq : u = s := Fin.ext (by omega)
  subst s
  have hvt := congrArg Prod.snd h
  change -(v.val : ℤ) = -(t.val : ℤ) at hvt
  have eq' : v = t := Fin.ext (by omega)
  subst t
  rfl

/-- The finite support allowed by all ray coefficients. -/
def admittedMonomials (f : Fan) (a : Fin f.rays.size → ℤ) (d : ℕ) : Finset (MonomialIndex d) :=
  Finset.univ.filter (fun i => ∀ j : Fin f.rays.size, 0 ≤ a j + rayDet (planeExponent i) f.rays[j])

@[simp] theorem mem_admittedMonomials {f : Fan} {a : Fin f.rays.size → ℤ} {d : ℕ}
    {i : MonomialIndex d} :
    i ∈ admittedMonomials f a d ↔ ∀ j : Fin f.rays.size, 0 ≤ a j + rayDet (planeExponent i) f.rays[j] :=
  by simp [admittedMonomials]

/-- The admitted monomials excluded by the one new ray inequality. -/
def cornerExclusions (f : Fan) (j : Fin f.rays.size) (a : Fin f.rays.size → ℤ)
    (m : ℤ) (d : ℕ) : Finset (MonomialIndex d) :=
  (admittedMonomials f a d).filter (fun i =>
    (a j + rayDet (planeExponent i) f.rays[j]) +
    (a (finRotate _ j) + rayDet (planeExponent i) f.rays[finRotate _ j]) < m)

theorem star_admitted (f : Fan) (j : Fin f.rays.size) (a : Fin f.rays.size → ℤ)
    (m : ℤ) (d : ℕ) :
    admittedMonomials (f.starSubdivide j) (Fan.starCoefficients f j a m) d =
      admittedMonomials f a d \ cornerExclusions f j a m d := by
  ext i
  simp only [Finset.mem_sdiff, cornerExclusions, Finset.mem_filter, mem_admittedMonomials]
  have inserted :
      (0 ≤ Fan.starCoefficients f j a m (f.starSubdivideInserted j) +
            rayDet (planeExponent i) (f.starSubdivide j).rays[f.starSubdivideInserted j]) ↔
      ¬(a j + rayDet (planeExponent i) f.rays[j] +
            (a (finRotate _ j) + rayDet (planeExponent i) f.rays[finRotate _ j]) < m) := by
    rw [Fan.starCoefficients_inserted, f.starSubdivide_get_inserted, rayDet_add_right]
    omega
  constructor
  · intro h
    have old (k : Fin f.rays.size) : 0 ≤ a k + rayDet (planeExponent i) f.rays[k] := by
      simpa only [Fan.starCoefficients_lift, f.starSubdivide_get_lift] using h (f.starSubdivideLift j k)
    exact ⟨old, fun ⟨_, excluded⟩ => inserted.mp (h _) excluded⟩
  · rintro ⟨old, valid⟩ k
    rcases f.starSubdivide_eq_inserted_or_lift j k with rfl | ⟨k, rfl⟩
    · exact inserted.mpr (fun h => valid ⟨old, h⟩)
    · simpa only [Fan.starCoefficients_lift, f.starSubdivide_get_lift] using old k

/-- The excluded monomials inject into the triangular jet index at the corner. -/
theorem twice_card_cornerExclusions_le (f : Fan) (j : Fin f.rays.size)
    (a : Fin f.rays.size → ℤ) (m : ℤ) (d : ℕ) :
    2 * (cornerExclusions f j a m d).card ≤ m.toNat * (m.toNat + 1) := by
  let k := finRotate f.rays.size j
  let excluded := cornerExclusions f j a m d
  let left (i : MonomialIndex d) := a j + rayDet (planeExponent i) f.rays[j]
  let right (i : MonomialIndex d) := a k + rayDet (planeExponent i) f.rays[k]
  have localBounds (i : {i // i ∈ excluded}) :
      0 ≤ left i.val ∧ 0 ≤ right i.val ∧ left i.val + right i.val < m := by
    obtain ⟨before, cut⟩ := Finset.mem_filter.mp i.property
    exact ⟨mem_admittedMonomials.mp before j, mem_admittedMonomials.mp before k, cut⟩
  let indices (i : {i // i ∈ excluded}) : JetIndex m.toNat :=
    let hp := localBounds i
    let ni : Fin m.toNat := ⟨(right i.val).toNat, by omega⟩
    ⟨ni, ⟨(left i.val).toNat, by change (left i.val).toNat < m.toNat - (right i.val).toNat; omega⟩⟩
  have chartInj := chart_exponents_injective
    (fun i : {i // i ∈ excluded} => planeExponent i.val)
    ((planeExponent_injective d).comp Subtype.val_injective)
    f.rays[j] f.rays[k] (f.smoothCycle.det_succ j) (a j) (a k)
    (fun i => ⟨(localBounds i).2.1, (localBounds i).1⟩)
  have hcard := Fintype.card_le_of_injective indices (by
    intro x y eq
    apply chartInj
    have hr := congrArg (fun q : JetIndex m.toNat => q.1.val) eq
    have hl := congrArg (fun q : JetIndex m.toNat => q.2.val) eq
    have flip (i : {i // i ∈ excluded}) :
        a j - rayDet f.rays[j] (planeExponent i.val) = left i.val := by
      dsimp [left]
      change a j - rayDet f.rays[j.val] (planeExponent i.val) =
        a j + rayDet (planeExponent i.val) f.rays[j.val]
      rw [rayDet_flip f.rays[j.val] (planeExponent i.val), sub_neg_eq_add]
    change ((right x.val).toNat, (a j - rayDet f.rays[j] (planeExponent x.val)).toNat) =
      ((right y.val).toNat, (a j - rayDet f.rays[j] (planeExponent y.val)).toNat)
    rw [flip x, flip y]
    exact Prod.ext hr hl)
  rw [Fintype.card_coe] at hcard
  rw [← twice_card_jets]
  exact Nat.mul_le_mul_left 2 hcard

/-- The monomials still admitted after all corner conditions were imposed. -/
theorem path_admitted_subset {f g : Fan} (path : Fan.StarPath f g) (d : ℕ) :
    ∀ a m, admittedMonomials g (Fan.StarPath.toricCoefficients path a m) d ⊆ admittedMonomials f a d := by
  induction path with
  | nil => intro a m; rw [Fan.StarPath.toricCoefficients_nil]
  | @cons f _ j tail ih =>
    intro a m
    rw [Fan.StarPath.toricCoefficients_cons]
    exact (ih _ _).trans (by rw [star_admitted]; exact Finset.sdiff_subset)

/-- The total number of lost monomials is bounded by the sum of the corner budgets. -/
theorem twice_card_path_exclusions_le {f g : Fan} (path : Fan.StarPath f g) (d : ℕ) :
    ∀ a (m : Fin path.edges.length → ℤ),
      2 * (admittedMonomials f a d \ admittedMonomials g (Fan.StarPath.toricCoefficients path a m) d).card ≤
        ∑ i, (m i).toNat * ((m i).toNat + 1) := by
  induction path with
  | nil => intro a m; simp [Fan.StarPath.edges]
  | @cons f _ j tail ih =>
    intro a m
    let a' := Fan.starCoefficients f j a (m (0 : Fin (tail.edges.length + 1)))
    let m' (i : Fin tail.edges.length) := m i.succ
    let before := admittedMonomials f a d
    let mid := admittedMonomials (f.starSubdivide j) a' d
    let final := admittedMonomials _ (Fan.StarPath.toricCoefficients tail a' m') d
    let excluded := cornerExclusions f j a (m (0 : Fin (tail.edges.length + 1))) d
    have hsub : final ⊆ mid := path_admitted_subset tail d a' m'
    have hm : mid = before \ excluded := star_admitted f j a (m (0 : Fin (tail.edges.length + 1))) d
    have hex : excluded ⊆ before := Finset.filter_subset _ _
    have hmid : mid ⊆ before := hm ▸ Finset.sdiff_subset
    have hsize : (before \ final).card = excluded.card + (mid \ final).card := by
      rw [Finset.card_sdiff_of_subset (hsub.trans hmid), Finset.card_sdiff_of_subset hsub]
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_le_card hex
      have eq := Finset.card_sdiff_of_subset hex
      change (before \ excluded).card = before.card - excluded.card at eq
      rw [← hm] at eq
      omega
    have hcorner := twice_card_cornerExclusions_le f j a (m (0 : Fin (tail.edges.length + 1))) d
    have htail := ih a' m'
    change 2 * (mid \ final).card ≤ ∑ i, (m' i).toNat * ((m' i).toNat + 1) at htail
    rw [Fan.StarPath.toricCoefficients_cons]
    change 2 * (before \ final).card ≤
      ∑ i : Fin (tail.edges.length + 1), (m i).toNat * ((m i).toNat + 1)
    rw [hsize, Nat.mul_add, Fin.sum_univ_succ]
    exact Nat.add_le_add hcorner htail

end ClusterFactorization.Descent
