/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Comparison
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Frame
import ClusterFactorization.Algebra.Group.NSMul
import ClusterFactorization.Algebra.Module.Primitive

/-!
# Inserting a primitive ray by stars

The two coefficients in the smooth cone are nonnegative integers. In its
interior, each star subtracts the smaller coefficient from the larger one.
-/

public section

namespace ClusterFactorization.Fan

/-- A sequence of legal stars, with each edge indexed in the fan at its step. -/
inductive StarPath : Fan → Fan → Type
  | nil (f : Fan) : StarPath f f
  | cons {f g : Fan} (edge : Fin f.rays.size) (rest : StarPath (f.starSubdivide edge) g) :
      StarPath f g

/-- Read off the edge positions in execution order. -/
@[expose, reducible] def StarPath.edges {f g : Fan} : StarPath f g → List ℕ
  | .nil _ => []
  | .cons edge rest => edge.val :: rest.edges

/-- Every step adds a ray to the fan. -/
theorem StarPath.rayCount {f g : Fan} (path : StarPath f g) :
    g.rays.size = f.rays.size + path.edges.length := by
  induction path with
  | nil => simp
  | @cons f g edge tail ih =>
    rw [ih, f.starSubdivide_size]
    change f.rays.size + 1 + tail.edges.length = f.rays.size + (tail.edges.length + 1)
    omega

/-- Concatenate two refinements. -/
@[expose] def StarPath.append {f g h : Fan} (path : StarPath f g) (rest : StarPath g h) :
    StarPath f h :=
  match path with
  | .nil _ => rest
  | .cons edge tail => .cons edge (tail.append rest)

/-- A change of the terminal fan by equality leaves the star path's edge indices unchanged. -/
@[expose] def StarPath.toEndpoint {f g g' : Fan} (path : StarPath f g) (h : g = g') :
    { q : StarPath f g' // q.edges = path.edges } :=
  h ▸ (⟨path, rfl⟩ : { q : StarPath f g // q.edges = path.edges })

/-- Every original ray persists in a star refinement. -/
theorem StarPath.ray_survives {f g : Fan} (path : StarPath f g) (j : Fin f.rays.size) :
    ∃ k : Fin g.rays.size, g.rays[k] = f.rays[j] := by
  induction path with
  | nil => exact ⟨j, rfl⟩
  | @cons f g edge _ ih =>
    obtain ⟨k, hk⟩ := ih (f.starSubdivideLift edge j)
    exact ⟨k, hk.trans (f.starSubdivide_get_lift edge j)⟩

/-- The computed path refines the native Tau Ceti fan. -/
theorem StarPath.isSubdivision {f g : Fan} (path : StarPath f g) :
    g.toToricFan.IsSubdivision f.toToricFan := by
  induction path with
  | nil => exact .refl _
  | @cons f g edge _ ih => exact ih.trans (f.starSubdivide_isSubdivision edge)

/-- The refined fan, the stars used to reach it, and the location of the prescribed ray. -/
structure RayRefinement (f : Fan) (u : ℤ × ℤ) where
  /-- The refined fan containing the requested ray. -/
  fan : Fan
  /-- The star-subdivision path from the original fan to the refined fan. -/
  path : StarPath f fan
  /-- The index of the requested ray in the refined fan. -/
  position : Fin fan.rays.size
  ray_eq : fan.rays[position] = u

/-- Insert the primitive vector with positive coordinates `(a,b)` at edge `j`. -/
def insertInCone (u : ℤ × ℤ) (f : Fan) (j : Fin f.rays.size) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hu : (a : ℤ) • f.rays[j] + (b : ℤ) • f.rays[finRotate _ j] = u) :
    RayRefinement f u :=
  let g := f.starSubdivide j
  if hlt : a < b then
    let edge := f.starSubdivideInserted j
    have hu' : (a : ℤ) • g.rays[edge] + ((b - a : ℕ) : ℤ) • g.rays[finRotate _ edge] = u := by
      simp only [edge, g, f.starSubdivide_succ_inserted, f.starSubdivide_get_lift, f.starSubdivide_get_inserted]
      have coeff := nsmul_add_sub_nsmul_add a b hlt.le f.rays[j] f.rays[finRotate _ j]
      simp only [natCast_zsmul]
      exact coeff.trans (by simpa only [natCast_zsmul] using hu)
    let r := insertInCone u g edge a (b - a) ha (Nat.sub_pos_of_lt hlt)
      ((Nat.coprime_sub_self_right hlt.le).mpr hab) hu'
    ⟨r.fan, .cons j r.path, r.position, r.ray_eq⟩
  else if hgt : b < a then
    let edge := f.starSubdivideLift j j
    have hu' : ((a - b : ℕ) : ℤ) • g.rays[edge] + (b : ℤ) • g.rays[finRotate _ edge] = u := by
      simp only [edge, g, f.starSubdivide_succ_edge, f.starSubdivide_get_lift, f.starSubdivide_get_inserted]
      have coeff := sub_nsmul_add_nsmul_add a b hgt.le f.rays[j] f.rays[finRotate _ j]
      simp only [natCast_zsmul]
      exact coeff.trans (by simpa only [natCast_zsmul] using hu)
    let r := insertInCone u g edge (a - b) b (Nat.sub_pos_of_lt hgt) hb
      ((Nat.coprime_sub_self_left hgt.le).mpr hab) hu'
    ⟨r.fan, .cons j r.path, r.position, r.ray_eq⟩
  else
    have heq : a = b := by omega
    have ha1 : a = 1 := by simpa [← heq, Nat.Coprime] using hab
    have hb1 : b = 1 := heq.symm.trans ha1
    ⟨g, .cons j (.nil g), f.starSubdivideInserted j, by
      rw [f.starSubdivide_get_inserted]
      simpa only [ha1, hb1, Nat.cast_one, one_smul] using hu⟩
termination_by a + b
decreasing_by all_goals omega


/-- Locate a primitive ray or insert it in the smooth cone whose interior contains it. -/
def ensureRay (f : Fan) (u : ℤ × ℤ) : Option (RayRefinement f u) := do
  let positions := List.finRange f.rays.size
  if h : u.1.gcd u.2 = 1 then
    match heq : positions.find? (fun j => f.rays[j] == u) with
    | some j =>
      some ⟨f, .nil f, j, by simpa using List.find?_some heq⟩
    | none =>
      let inCone (j : Fin f.rays.size) :=
        decide (0 < rayDet u f.rays[finRotate _ j] ∧ 0 < rayDet f.rays[j] u)
      match hed : positions.find? inCone with
      | none => none
      | some j =>
        have hc : 0 < rayDet u f.rays[finRotate _ j] ∧ 0 < rayDet f.rays[j] u :=
          have found : inCone j = true := List.find?_some hed
          of_decide_eq_true found
        let a := (rayDet u f.rays[finRotate _ j]).toNat
        let b := (rayDet f.rays[j] u).toNat
        have ha : (a : ℤ) = rayDet u f.rays[finRotate _ j] :=
          Int.toNat_of_nonneg hc.1.le
        have hb : (b : ℤ) = rayDet f.rays[j] u :=
          Int.toNat_of_nonneg hc.2.le
        have hu : (a : ℤ) • f.rays[j] + (b : ℤ) • f.rays[finRotate _ j] = u := by
          rw [ha, hb]
          exact determinant_coordinates _ _ _ (f.smoothCycle.det_succ j)
        have coprime : a.Coprime b :=
          (TauCeti.isPrimitive_pair_of_gcd_eq_one h).coprime_of_eq_nsmul_add_nsmul
            (by simpa only [natCast_zsmul] using hu)
        some (insertInCone u f j a b (by omega) (by omega) coprime hu)
  else
    none


/-- A vector has nonnegative integer coordinates in some adjacent basis of a complete fan. -/
theorem exists_nonnegative_adjacent_coefficients (f : Fan) (u : ℤ × ℤ) :
    ∃ j : Fin f.rays.size,
      0 ≤ rayDet u f.rays[finRotate _ j] ∧ 0 ≤ rayDet f.rays[j] u ∧
      rayDet u f.rays[finRotate _ j] • f.rays[j] +
        rayDet f.rays[j] u • f.rays[finRotate _ j] = u := by
  let x : Fin 2 → ℝ := ![(u.1 : ℝ), (u.2 : ℝ)]
  obtain ⟨j, hj⟩ := f.exists_mem_adjacentCone x
  have hreal := (f.mem_adjacentCone_iff j x).mp hj
  let A := rayDet u f.rays[finRotate _ j]
  let B := rayDet f.rays[j] u
  have hA : 0 ≤ A := by
    exact_mod_cast (show (0 : ℝ) ≤ (A : ℝ) by
      simpa [A, rayDet, Matrix.det_fin_two_of, x, Fan.realRay, mul_comm] using hreal.2)
  have hB : 0 ≤ B := by
    exact_mod_cast (show (0 : ℝ) ≤ (B : ℝ) by
      simpa [B, rayDet, Matrix.det_fin_two_of, x, Fan.realRay, mul_comm] using hreal.1)
  exact ⟨j, hA, hB, determinant_coordinates _ _ _ (f.smoothCycle.det_succ j)⟩

/-- The rays of a complete fan generate every integer vector by nonnegative integer combinations. -/
theorem exists_nonnegative_ray_coefficients (f : Fan) (u : ℤ × ℤ) :
    ∃ a : Fin f.rays.size → ℤ, (∀ i, 0 ≤ a i) ∧
      (∑ i : Fin f.rays.size, a i • f.rays[i]) = u := by
  obtain ⟨j, hA, hB, he⟩ := f.exists_nonnegative_adjacent_coefficients u
  let k := finRotate f.rays.size j
  let A := rayDet u f.rays[k]
  let B := rayDet f.rays[j] u
  let a : Fin f.rays.size → ℤ := Pi.single j A + Pi.single k B
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hA' : 0 ≤ A := hA
    have hB' : 0 ≤ B := hB
    simp only [a, Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  · simp only [a, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact he

/-- Every ray of a complete fan can occur with positive coefficient in a relation. -/
theorem exists_positive_ray_relation (f : Fan) :
    ∃ w : Fin f.rays.size → ℤ, (∀ i, 0 < w i) ∧
      (∑ i : Fin f.rays.size, w i • f.rays[i]) = 0 := by
  classical
  choose a hnonneg hbalance using fun j : Fin f.rays.size =>
    f.exists_nonnegative_ray_coefficients (-f.rays[j])
  let w (i : Fin f.rays.size) := 1 + ∑ j, a j i
  refine ⟨w, fun i => ?_, ?_⟩
  · have h := Finset.sum_nonneg (s := Finset.univ) fun j _ => hnonneg j i
    exact Int.add_pos_of_pos_of_nonneg Int.zero_lt_one h
  · simp only [w, add_smul, one_smul, Finset.sum_add_distrib, Finset.sum_smul]
    rw [Finset.sum_comm (f := fun i j : Fin f.rays.size => a j i • f.rays[i])]
    simp only [hbalance, Finset.sum_neg_distrib, add_neg_cancel]

private theorem existing_or_interior (f : Fan) (u : ℤ × ℤ) (hprim : u.1.gcd u.2 = 1) :
    (∃ j : Fin f.rays.size, f.rays[j] = u) ∨
      ∃ j : Fin f.rays.size, 0 < rayDet u f.rays[finRotate _ j] ∧ 0 < rayDet f.rays[j] u := by
  obtain ⟨j, hA, hB, eq⟩ := f.exists_nonnegative_adjacent_coefficients u
  let A := rayDet u f.rays[finRotate _ j]
  let B := rayDet f.rays[j] u
  have hA' : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hA
  have hB' : (B.toNat : ℤ) = B := Int.toNat_of_nonneg hB
  have huv : (A.toNat : ℤ) • f.rays[j] + (B.toNat : ℤ) • f.rays[finRotate _ j] = u := by
    rw [hA', hB']
    exact eq
  have hc := (TauCeti.isPrimitive_pair_of_gcd_eq_one hprim).coprime_of_eq_nsmul_add_nsmul
    (by simpa only [natCast_zsmul] using huv)
  by_cases hA0 : A = 0
  · left
    have hAz : A.toNat = 0 := by simp [hA0]
    have hB1 : B.toNat = 1 := by simpa [hAz, Nat.Coprime] using hc
    exact ⟨finRotate _ j, by simpa only [hAz, hB1, Nat.cast_zero, Nat.cast_one, zero_smul,
      one_smul, zero_add] using huv⟩
  · by_cases hB0 : B = 0
    · left
      have hBz : B.toNat = 0 := by simp [hB0]
      have hA1 : A.toNat = 1 := by simpa [hBz, Nat.Coprime] using hc
      exact ⟨j, by simpa only [hBz, hA1, Nat.cast_zero, Nat.cast_one, zero_smul,
        one_smul, add_zero] using huv⟩
    · exact Or.inr ⟨j, by omega, by omega⟩

/-- The complete fan covers every primitive direction, so the finite search succeeds. -/
theorem ensureRay_isSome (f : Fan) (u : ℤ × ℤ) (hu : u.1.gcd u.2 = 1) :
    (f.ensureRay u).isSome = true := by
  unfold ensureRay
  simp only [hu, dite_true]
  split
  · rfl
  · rename_i hnone
    split
    · rename_i hnoCone
      obtain he | hi := existing_or_interior f u hu
      · obtain ⟨j, hj⟩ := he
        have hno := List.find?_eq_none.mp hnone j (List.mem_finRange j)
        simp [hj] at hno
      · obtain ⟨j, hj⟩ := hi
        have hno := List.find?_eq_none.mp hnoCone j (List.mem_finRange j)
        exact (hno (decide_eq_true hj)).elim
    · rfl


/-- A refinement containing a finite list of prescribed rays. -/
structure ListRefinement (f : Fan) (rays : List (ℤ × ℤ)) where
  /-- The resulting fan containing the listed rays. -/
  fan : Fan
  /-- The star subdivisions used to insert all the listed rays. -/
  path : StarPath f fan
  contains : ∀ u ∈ rays, ∃ j : Fin fan.rays.size, fan.rays[j] = u

private def insertPrimitive (f : Fan) (u : ℤ × ℤ) (h : u.1.gcd u.2 = 1) :
    RayRefinement f u :=
  (f.ensureRay u).get (f.ensureRay_isSome u h)

/-- Refine in the order of the prescribed primitive rays, retaining all rays already inserted. -/
def ensureRays (f : Fan) (rays : List (ℤ × ℤ)) (h : ∀ u ∈ rays, u.1.gcd u.2 = 1) :
    ListRefinement f rays := by
  induction rays generalizing f with
  | nil => exact ⟨f, .nil f, by simp⟩
  | cons u rays ih =>
    let step := insertPrimitive f u (h u (by simp))
    let rest := ih step.fan (fun v hv => h v (List.mem_cons_of_mem _ hv))
    exact ⟨rest.fan, step.path.append rest.path, by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · obtain ⟨j, hj⟩ := rest.path.ray_survives step.position
        exact ⟨j, hj.trans step.ray_eq⟩
      · exact rest.contains v hv⟩

/-- Compute a star refinement containing the rays of the second fan. -/
def ensureFanRays (f g : Fan) : ListRefinement f g.rays.toList :=
  f.ensureRays g.rays.toList (fun u hu => by
    rw [List.mem_iff_getElem] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    simpa using g.smoothCycle.primitive ⟨i, by simpa using hi⟩)

private theorem mediant_or_adjacent (fine coarse : Fan)
    (contains : ∀ j : Fin coarse.rays.size, ∃ k : Fin fine.rays.size, fine.rays[k] = coarse.rays[j])
    (i : Fin coarse.rays.size) :
    (∃ k : Fin fine.rays.size, fine.rays[k] = coarse.rays[i] + coarse.rays[finRotate _ i]) ∨
      ∃ k : Fin fine.rays.size, fine.rays[k] = coarse.rays[i] ∧
        fine.rays[finRotate _ k] = coarse.rays[finRotate _ i] := by
  let u := coarse.rays[i]
  let v := coarse.rays[finRotate _ i]
  let w := u + v
  have primitive : w.1.gcd w.2 = 1 := by
    let j := coarse.starSubdivideInserted i
    have same : (coarse.starSubdivide i).rays[j] = w := coarse.starSubdivide_get_inserted i
    rw [← same]
    exact (coarse.starSubdivide i).smoothCycle.primitive j
  obtain present | ⟨j, hA, hB⟩ := existing_or_interior fine w primitive
  · exact .inl present
  right
  let x := fine.rays[j]
  let y := fine.rays[finRotate _ j]
  let a (z : ℤ × ℤ) := rayDet z y
  let b (z : ℤ × ℤ) := rayDet x z
  have basis : rayDet x y = 1 := fine.smoothCycle.det_succ j
  have det : rayDet u v = 1 := coarse.smoothCycle.det_succ i
  obtain ⟨iu, hu⟩ := contains i
  obtain ⟨iv, hv⟩ := contains (finRotate _ i)
  have notInsideU : ¬ (0 < b u ∧ 0 < a u) := by
    rintro ⟨left, right⟩
    exact fine.no_ray_strictly_between j iu (by simpa only [hu] using left)
      (by simpa only [hu] using right)
  have notInsideV : ¬ (0 < b v ∧ 0 < a v) := by
    rintro ⟨left, right⟩
    exact fine.no_ray_strictly_between j iv (by simpa only [hv] using left)
      (by simpa only [hv] using right)
  have A : a w = a u + a v := rayDet_add_left _ _ _
  have B : b w = b u + b v := rayDet_add_right _ _ _
  have positiveA : 0 < a w := hA
  have positiveB : 0 < b w := hB
  have one : a u * b w - b u * a w = 1 := by
    change rayDet u y * rayDet x w - rayDet x u * rayDet w y = 1
    rw [← rayDet_basis_coordinates x y u w basis]
    simp only [w, rayDet_add_right, rayDet_self, zero_add, det]
  have au : 0 < a u := by
    by_contra! nonpos
    have bu : b u < 0 := by
      by_contra! nonneg
      have first := mul_nonpos_of_nonpos_of_nonneg nonpos positiveB.le
      have second := mul_nonneg nonneg positiveA.le
      omega
    exact notInsideV ⟨by omega, by omega⟩
  have bu : b u ≤ 0 := le_of_not_gt fun h => notInsideU ⟨h, au⟩
  have bu_zero : b u = 0 := by
    by_contra! nonzero
    have first : 1 ≤ a u * b w :=
      one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    have second := mul_neg_of_neg_of_pos (lt_of_le_of_ne bu nonzero) positiveA
    omega
  have product : a u * b w = 1 := by simpa only [bu_zero, zero_mul, sub_zero] using one
  have values := Int.mul_eq_one_iff_eq_one_or_neg_one.mp product
  have au_one : a u = 1 := by omega
  have bw_one : b w = 1 := by omega
  have bv_one : b v = 1 := by omega
  have av_zero : a v = 0 := by
    have upper : a v ≤ 0 := le_of_not_gt fun h => notInsideV ⟨by omega, h⟩
    omega
  have coordsU := determinant_coordinates x y u basis
  have coordsV := determinant_coordinates x y v basis
  change a u • x + b u • y = u at coordsU
  change a v • x + b v • y = v at coordsV
  exact ⟨j, by simpa only [au_one, bu_zero, one_smul, zero_smul, add_zero] using coordsU,
    by simpa only [av_zero, bv_one, zero_smul, one_smul, zero_add] using coordsV⟩

private theorem rayCount_le_of_subset {fine coarse : Fan}
    (contains : ∀ j : Fin coarse.rays.size, ∃ k : Fin fine.rays.size, fine.rays[k] = coarse.rays[j]) :
    coarse.rays.size ≤ fine.rays.size := by
  choose forward values using contains
  have injective : Function.Injective forward := by
    intro i j same
    apply coarse.ray_index_injective
    change coarse.rays[i] = coarse.rays[j]
    rw [← values i, ← values j, same]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective forward injective

private structure RefinementIn (coarse fine : Fan) where
  fan : Fan
  path : StarPath coarse fan
  pairs : ∀ i : Fin fan.rays.size, ∃ j : Fin fine.rays.size,
    fan.rays[i] = fine.rays[j] ∧ fan.rays[finRotate _ i] = fine.rays[finRotate _ j]

/-- Insert only rays of the given fine fan, stopping when the cyclic edges coincide. -/
private def refineIn (fine coarse : Fan)
    (contains : ∀ j : Fin coarse.rays.size, ∃ k : Fin fine.rays.size, fine.rays[k] = coarse.rays[j]) :
    RefinementIn coarse fine :=
  let present (i : Fin coarse.rays.size) :=
    fine.rays.contains (coarse.rays[i] + coarse.rays[finRotate _ i])
  match selected : (List.finRange coarse.rays.size).find? present with
  | none => ⟨coarse, .nil coarse, by
      intro i
      obtain ray | ⟨j, left, right⟩ := mediant_or_adjacent fine coarse contains i
      · obtain ⟨j, same⟩ := ray
        have absent := List.find?_eq_none.mp selected i (List.mem_finRange i)
        exact (absent (Array.contains_iff_mem.mpr
          (Array.mem_iff_getElem.mpr ⟨j.val, j.isLt, same⟩))).elim
      · exact ⟨j, left.symm, right.symm⟩⟩
  | some i =>
    let next := coarse.starSubdivide i
    have retained (j : Fin next.rays.size) : ∃ k : Fin fine.rays.size, fine.rays[k] = next.rays[j] := by
      rcases coarse.starSubdivide_eq_inserted_or_lift i j with h | ⟨k, h⟩
      · subst j
        have found : present i = true := List.find?_some selected
        have mem := Array.contains_iff_mem.mp found
        obtain ⟨l, bound, same⟩ := Array.mem_iff_getElem.mp mem
        exact ⟨⟨l, bound⟩, same.trans (coarse.starSubdivide_get_inserted i).symm⟩
      · subst j
        obtain ⟨l, same⟩ := contains k
        exact ⟨l, same.trans (coarse.starSubdivide_get_lift i k).symm⟩
    let rest := refineIn fine next retained
    ⟨rest.fan, .cons i rest.path, rest.pairs⟩
termination_by fine.rays.size - coarse.rays.size
decreasing_by
  have available := rayCount_le_of_subset retained
  change (coarse.starSubdivide i).rays.size ≤ fine.rays.size at available
  rw [coarse.starSubdivide_size] at available ⊢
  omega

/-- Two ray cycles with corresponding adjacent pairs determine the same native fan. -/
theorem toToricFan_eq_of_adjacentPairs (f g : Fan)
    (h : ∀ i : Fin f.rays.size, ∃ j : Fin g.rays.size,
      f.rays[i] = g.rays[j] ∧ f.rays[finRotate _ i] = g.rays[finRotate _ j]) :
    f.toToricFan = g.toToricFan := by
  apply f.toToricFan_eq_of_cones_subset
  intro σ hσ
  obtain ⟨i, hface⟩ := f.mem_toToricFan_cones.mp hσ
  obtain ⟨j, h₀, h₁⟩ := h i
  have real_eq (i : Fin f.rays.size) (j : Fin g.rays.size) (h : f.rays[i] = g.rays[j]) :
      f.realRay i = g.realRay j := by simp [Fan.realRay, h]
  have hc : f.adjacentCone i = g.adjacentCone j := by
    rw [f.adjacentCone_eq_hull, g.adjacentCone_eq_hull, real_eq _ _ h₀, real_eq _ _ h₁]
  exact g.mem_toToricFan_cones.mpr ⟨j, hc ▸ hface⟩

/-- The common subdivision, with one star path from each original fan. The array
representatives may differ by the choice of starting ray. -/
structure CommonRefinement (f g : Fan) where
  /-- The common refinement expressed in the first fan's lattice frame. -/
  left : Fan
  /-- The common refinement expressed in the second fan's lattice frame. -/
  right : Fan
  /-- The subdivision path extending the first fan. -/
  leftPath : StarPath f left
  /-- The subdivision path extending the second fan. -/
  rightPath : StarPath g right
  fan_eq : left.toToricFan = right.toToricFan
  /-- The lattice frame identifying the two expressions of the common refinement. -/
  frame : FrameChange right left

/-- Compute a common subdivision by inserting the second fan's rays into the first,
then constructing a star path from the second fan using only rays of that subdivision. -/
def commonRefinement (f g : Fan) : CommonRefinement f g :=
  let left := f.ensureFanRays g
  let right := refineIn left.fan g (fun j => left.contains g.rays[j] (by simp))
  ⟨left.fan, right.fan, left.path, right.path, (toToricFan_eq_of_adjacentPairs _ _ right.pairs).symm,
    FrameChange.ofAdjacentPairs _ _ right.pairs⟩

end ClusterFactorization.Fan
