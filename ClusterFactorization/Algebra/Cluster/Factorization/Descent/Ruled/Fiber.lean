/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.Basic
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Order

/-! # High multiplicity centers on the two ruled fibers -/

public section

namespace ClusterFactorization.Descent

variable (p : PresentationShape) {k : ℕ} {base : Fan}
  (frame : Fan.FrameChange (hirzebruchFan k) base) (source : Fan.StarPath base p.fan)

/-- Both endpoint positions of a proper corner belong to the marked ruled base. -/
private theorem properCorner_markedEnds {i : Fin source.edges.length}
    (proper : IsProperCenter p source (.inl i)) :
    ∃ j : Fin 4, ∀ u : Fin 4,
      OnBaseRay p source (frame.rays u) (.inl i) ↔ u = j ∨ u = finRotate 4 j := by
  let first := source.cornerFirst i proper
  let j : Fin 4 := frame.rays.symm first.edge
  have hj : frame.rays j = first.edge := frame.rays.apply_symm_apply _
  have hnext : frame.rays (finRotate 4 j) = finRotate _ first.edge :=
    (frame.succ_eq j).trans (congrArg (finRotate _) hj)
  refine ⟨j, fun u => ?_⟩
  change source.rayIncidence (frame.rays u) i ≠ 0 ↔ _
  rw [first.incidence_eq, base.starEndpointCoefficient_ne_zero_iff, ← hnext, ← hj]
  constructor
  · rintro (ha | ha)
    · exact Or.inl (frame.rays.injective ha)
    · exact Or.inr (frame.rays.injective ha)
  · rintro (ha | ha)
    · exact Or.inl (congrArg frame.rays ha)
    · exact Or.inr (congrArg frame.rays ha)

/-- A proper corner is incident to a marked fiber. -/
theorem properCorner_on_markedFiber {i : Fin source.edges.length}
    (proper : IsProperCenter p source (.inl i)) :
    ∃ u : Fin 4, (u = 1 ∨ u = 3) ∧ OnBaseRay p source (frame.rays u) (.inl i) := by
  obtain ⟨j, incidence⟩ := properCorner_markedEnds p frame source proper
  have ends : ∀ j : Fin 4, (j = 1 ∨ j = 3) ∨ (finRotate 4 j = 1 ∨ finRotate 4 j = 3) := by decide
  rcases ends j with first | next
  · exact ⟨j, first, (incidence j).2 (Or.inl rfl)⟩
  · exact ⟨finRotate 4 j, next, (incidence _).2 (Or.inr rfl)⟩

/-- A proper corner cannot lie on the two opposite marked sections. -/
theorem properCorner_not_bothSections {i : Fin source.edges.length}
    (proper : IsProperCenter p source (.inl i))
    (first : OnBaseRay p source (frame.rays (0 : Fin 4)) (.inl i))
    (second : OnBaseRay p source (frame.rays (2 : Fin 4)) (.inl i)) : False := by
  obtain ⟨j, incidence⟩ := properCorner_markedEnds p frame source proper
  have impossible : ∀ j : Fin 4, ¬ ((0 = j ∨ 0 = finRotate 4 j) ∧ (2 = j ∨ 2 = finRotate 4 j)) := by decide
  exact impossible j ⟨(incidence 0).1 first, (incidence 2).1 second⟩

/-- Centers incident to the opposite marked sections are distinct. -/
theorem oppositeSections_distinct (c d : Fin source.edges.length ⊕ Fin p.labels.size)
    (proper : IsProperCenter p source c)
    (first : OnBaseRay p source (frame.rays (0 : Fin 4)) c)
    (second : OnBaseRay p source (frame.rays (2 : Fin 4)) d) : c ≠ d := by
  intro same
  subst d
  cases c with
  | inl i => exact properCorner_not_bothSections p frame source proper first second
  | inr i =>
    have h : (0 : Fin 4) = 2 := frame.rays.injective
      (source.rayPosition_injective ((show p.labels[i] =
        source.rayPosition (frame.rays (0 : Fin 4)) from first).symm.trans second))
    exact (by decide : (0 : Fin 4) ≠ 2) h

private theorem properCorner_on_section {i : Fin source.edges.length}
    (proper : IsProperCenter p source (.inl i)) :
    ∃ u : Fin 4, (u = 0 ∨ u = 2) ∧ OnBaseRay p source (frame.rays u) (.inl i) := by
  obtain ⟨j, incidence⟩ := properCorner_markedEnds p frame source proper
  have ends : ∀ j : Fin 4, (j = 0 ∨ j = 2) ∨ (finRotate 4 j = 0 ∨ finRotate 4 j = 2) := by decide
  rcases ends j with first | next
  · exact ⟨j, first, (incidence j).2 (Or.inl rfl)⟩
  · exact ⟨finRotate 4 j, next, (incidence _).2 (Or.inr rfl)⟩

/-- If both sections have no high proper center, every high center is an interior
label on a base fiber. -/
theorem highCenter_on_fiber (x : p.LatticeCoordinates)
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p source x c)
    (boundary : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' x (p.boundaryClass u))
    (sections : ∀ (u : Fin 4), u = 0 ∨ u = 2 → ∀ c, IsProperCenter p source c →
      OnBaseRay p source (frame.rays u) c →
        2 * centerMultiplicity p source x c ≤ (hirzebruchPathCoefficients p k frame source x).sectionCoeff)
    (c : Fin source.edges.length ⊕ Fin p.labels.size)
    (high : (hirzebruchPathCoefficients p k frame source x).sectionCoeff <
      2 * centerMultiplicity p source x c) :
    ∃ i : Fin p.labels.size, c = .inr i ∧
      ∃ u : Fin 4, (u = 1 ∨ u = 3) ∧ OnBaseRay p source (frame.rays u) (.inr i) := by
  rcases Descent.high_properLabel_or_corner p source x nonnegative boundary 2
      (hirzebruchPathCoefficients p k frame source x).sectionCoeff (by decide) c high with
      ⟨⟨i, rfl⟩, proper⟩ | ⟨j, proper, large⟩
  · refine ⟨i, rfl, ?_⟩
    have noncorner := proper
    change ∀ j, p.labels[i] ≠ source.cornerPosition j at noncorner
    rcases source.rayPosition_or_cornerPosition p.labels[i] with ⟨ray, hray⟩ | ⟨j, hj⟩
    · let u : Fin 4 := frame.rays.symm ray
      have hu : frame.rays u = ray := frame.rays.apply_symm_apply ray
      have incidence : OnBaseRay p source (frame.rays u) (.inr i) := by
        change p.labels[i] = source.rayPosition (frame.rays u)
        rw [hu, hray]
      have four : ∀ u : Fin 4, (u = 0 ∨ u = 2) ∨ (u = 1 ∨ u = 3) := by decide
      rcases four u with h | h
      · exact (not_lt_of_ge (sections u h (.inr i) proper incidence) high).elim
      · exact ⟨u, h, incidence⟩
    · exact (noncorner j hj.symm).elim
  · obtain ⟨u, hu, incidence⟩ := properCorner_on_section p frame source proper
    exact (not_lt_of_ge (sections u hu (.inl j) proper incidence) large).elim

section

variable (x : p.LatticeCoordinates) (nonnegative : ∀ c, 0 ≤ centerMultiplicity p source x c)
  (boundary : ∀ j, let v := (p.fan.gram p.labels.size).toBilin' x (p.boundaryClass j)
    0 ≤ v ∧ v ≤ 1)

include nonnegative boundary

/-- A set of centers on either marked fiber has total multiplicity at most the fiber degree. -/
theorem ruledFiber_multiplicity_le (u : Fin 4) (hu : u = 1 ∨ u = 3)
    (centers : Finset (Fin source.edges.length ⊕ Fin p.labels.size))
    (incident : ∀ c ∈ centers, OnBaseRay p source (frame.rays u) c) :
    (∑ c ∈ centers, centerMultiplicity p source x c) ≤
      (hirzebruchPathCoefficients p k frame source x).sectionCoeff := by
  have htoric : base.toricBoundary p.labels.size (frame.rays u) =
      base.toricBoundary p.labels.size (frame.rays (hirzebruchFiberRay k)) := by
    rcases hu with rfl | rfl
    · have h := congrArg (frame.coordinates p.labels.size) (hirzebruchFiber_eq_next k p.labels.size)
      rw [frame.coordinates_toricBoundary, frame.coordinates_toricBoundary] at h
      exact h
    · rfl
  have bound := onBaseRay_multiplicity_le p source x (frame.rays u) nonnegative (boundary _) centers incident
  rw [htoric, (hirzebruchPathCoefficients_pairings p k frame source x).1] at bound
  exact bound

/-- Each center on a marked fiber has multiplicity at most the fiber degree. -/
theorem ruledFiber_center_le_degree (u : Fin 4) (hu : u = 1 ∨ u = 3)
    (c : Fin source.edges.length ⊕ Fin p.labels.size)
    (incident : OnBaseRay p source (frame.rays u) c) :
    centerMultiplicity p source x c ≤
      (hirzebruchPathCoefficients p k frame source x).sectionCoeff := by
  have bound := ruledFiber_multiplicity_le p frame source x nonnegative boundary u hu {c} (fun j hj => by
    obtain rfl : j = c := Finset.mem_singleton.mp hj
    exact incident)
  simpa only [Finset.sum_singleton] using bound

/-- Two distinct centers on a marked fiber have combined multiplicity at most its degree. -/
theorem ruledFiber_pair_multiplicity_le (u : Fin 4) (hu : u = 1 ∨ u = 3)
    {c d : Fin source.edges.length ⊕ Fin p.labels.size}
    (different : c ≠ d)
    (hc : OnBaseRay p source (frame.rays u) c)
    (hd : OnBaseRay p source (frame.rays u) d) :
    centerMultiplicity p source x c +
      centerMultiplicity p source x d ≤
      (hirzebruchPathCoefficients p k frame source x).sectionCoeff := by
  have bound := ruledFiber_multiplicity_le p frame source x nonnegative boundary u hu {c, d} (by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hc
    · exact hd)
  rwa [Finset.sum_pair different] at bound

/-- Two distinct centers on the same fiber cannot both exceed half of its degree. -/
theorem ruledFiber_high_unique (u : Fin 4) (hu : u = 1 ∨ u = 3)
    {c d : Fin source.edges.length ⊕ Fin p.labels.size}
    (hc : OnBaseRay p source (frame.rays u) c)
    (hd : OnBaseRay p source (frame.rays u) d)
    (high_c : (hirzebruchPathCoefficients p k frame source x).sectionCoeff <
      2 * centerMultiplicity p source x c)
    (high_d : (hirzebruchPathCoefficients p k frame source x).sectionCoeff <
      2 * centerMultiplicity p source x d) : c = d := by
  by_contra different
  have bound := ruledFiber_pair_multiplicity_le p frame source x nonnegative boundary u hu different hc hd
  omega

end

/-- The centers whose multiplicities strictly exceed half the fiber degree. -/
def ruledHighCenters (x : p.LatticeCoordinates) : Finset (Fin source.edges.length ⊕ Fin p.labels.size) :=
  Finset.univ.filter (fun c => (hirzebruchPathCoefficients p k frame source x).sectionCoeff <
     2 * centerMultiplicity p source x c)

@[simp] theorem mem_ruledHighCenters (x : p.LatticeCoordinates)
    (c : Fin source.edges.length ⊕ Fin p.labels.size) :
    c ∈ ruledHighCenters p frame source x ↔ (hirzebruchPathCoefficients p k frame source x).sectionCoeff <
      2 * centerMultiplicity p source x c := by
  simp [ruledHighCenters]

section

variable (x : p.LatticeCoordinates) (nonnegative : ∀ c, 0 ≤ centerMultiplicity p source x c)
  (boundary : ∀ j, let v := (p.fan.gram p.labels.size).toBilin' x (p.boundaryClass j)
    0 ≤ v ∧ v ≤ 1)

include nonnegative boundary

/-- One high proper center per marked fiber, in marked fiber order. -/
def ruledHighFiberCenters : List (Fin 4 × (Fin source.edges.length ⊕ Fin p.labels.size)) :=
  ([1, 3] : List (Fin 4)).filterMap (fun u =>
    (findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) u).map (fun c => (u, c.val)))

/-- Uniqueness on a fiber identifies the output of the existing proper-center search. -/
theorem findRuledCenterOnFiber_value (u : Fin 4) (fiber : u = 1 ∨ u = 3)
    (c : Fin source.edges.length ⊕ Fin p.labels.size)
    (proper : IsProperCenter p source c)
    (onRay : OnBaseRay p source (frame.rays u) c)
    (high : (hirzebruchPathCoefficients p k frame source x).sectionCoeff <
      2 * centerMultiplicity p source x c) :
    (findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) u).map Subtype.val = some c := by
  cases search : findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) u with
  | none =>
    exact (not_lt_of_ge ((findRuledCenterOnRay_none_iff p frame source x nonnegative (fun u => (boundary u).1) u).mp search c proper onRay) high).elim
  | some chosen =>
    have eq := ruledFiber_high_unique p frame source x nonnegative boundary u fiber chosen.property.2 onRay
      chosen.property.1.2 high
    simp only [Option.map_some, eq]

/-- The finite fiber searches give exactly the high proper centers on those two fibers. -/
theorem mem_ruledHighFiberCenters (u : Fin 4)
    (c : Fin source.edges.length ⊕ Fin p.labels.size) :
    (u, c) ∈ ruledHighFiberCenters p frame source x nonnegative boundary ↔
      (u = 1 ∨ u = 3) ∧ IsProperCenter p source c ∧
        OnBaseRay p source (frame.rays u) c ∧
        c ∈ ruledHighCenters p frame source x := by
  unfold ruledHighFiberCenters
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, found⟩
    cases search : findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) v with
    | none => simp [search] at found
    | some chosen =>
      simp only [search, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨by simpa using hv, chosen.property.1.1, chosen.property.2,
        (mem_ruledHighCenters p frame source x _).mpr chosen.property.1.2⟩
  · rintro ⟨fiber, proper, onRay, mem⟩
    have high := (mem_ruledHighCenters p frame source x c).mp mem
    refine ⟨u, by simpa using fiber, ?_⟩
    simpa only [Option.map_map, Function.comp_def, Option.map_some] using
      congrArg (Option.map (fun j => (u, j)))
        (findRuledCenterOnFiber_value p frame source x nonnegative boundary u fiber c proper onRay high)

/-- When the sections contain no high proper center, the fiber searches enumerate all high centers. -/
theorem ruledHighFiberCenters_toFinset
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) u = none) :
    ((ruledHighFiberCenters p frame source x nonnegative boundary).map Prod.snd).toFinset =
      ruledHighCenters p frame source x := by
  ext c
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨u, c'⟩, hc, rfl⟩
    exact ((mem_ruledHighFiberCenters p frame source x nonnegative boundary u c').mp hc).2.2.2
  · intro hc
    have high := (mem_ruledHighCenters p frame source x c).mp hc
    obtain ⟨i, rfl, u, fiber, onRay⟩ := highCenter_on_fiber p frame source x nonnegative (fun u => (boundary u).1)
      (fun u hu => (findRuledCenterOnRay_none_iff p frame source x nonnegative _ u).mp (sections u hu)) c high
    exact ⟨(u, .inr i), (mem_ruledHighFiberCenters p frame source x nonnegative boundary _ _).mpr
      ⟨fiber, onRay.label_proper, onRay, hc⟩, rfl⟩

/-- The two searches cannot emit the same initial center. -/
theorem ruledHighFiberCenters_nodup
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) u = none) :
    ((ruledHighFiberCenters p frame source x nonnegative boundary).map Prod.snd).Nodup := by
  unfold ruledHighFiberCenters
  cases one : findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) 1 with
  | none =>
    cases three : findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) 3 <;> simp [one, three]
  | some first =>
    cases three : findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) 3 with
    | none => simp [one, three]
    | some second =>
      have different : first.val ≠ second.val := by
        intro eq
        have hx := first.property.2
        have hy : OnBaseRay p source (frame.rays (3 : Fin 4)) first.val := eq ▸ second.property.2
        obtain ⟨i, label, _, _, _⟩ := highCenter_on_fiber p frame source x nonnegative (fun u => (boundary u).1)
          (fun u hu => (findRuledCenterOnRay_none_iff p frame source x nonnegative _ u).mp (sections u hu))
          first.val first.property.1.2
        rw [label] at hx hy
        change p.labels[i] = source.rayPosition (frame.rays (1 : Fin 4)) at hx
        change p.labels[i] = source.rayPosition (frame.rays (3 : Fin 4)) at hy
        have same : (1 : Fin 4) = 3 := frame.rays.injective (source.rayPosition_injective (hx.symm.trans hy))
        exact (by decide : (1 : Fin 4) ≠ 3) same
      simpa [one, three] using different

/-- The number of tracked fibers equals the number of high centers in the initial state. -/
theorem ruledHighFiberCenters_length
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) u = none) :
    (ruledHighFiberCenters p frame source x nonnegative boundary).length = (ruledHighCenters p frame source x).card := by
  rw [← ruledHighFiberCenters_toFinset p frame source x nonnegative boundary sections,
    List.toFinset_card_of_nodup (ruledHighFiberCenters_nodup p frame source x nonnegative boundary sections), List.length_map]

/-- The sum over tracked results equals the initial sum over high centers. -/
theorem ruledHighFiberCenters_sum
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) u = none)
    (m : (Fin source.edges.length ⊕ Fin p.labels.size) → ℤ) :
    ((ruledHighFiberCenters p frame source x nonnegative boundary).map (m ∘ Prod.snd)).sum =
      ∑ c ∈ ruledHighCenters p frame source x, m c := by
  let l := (ruledHighFiberCenters p frame source x nonnegative boundary).map Prod.snd
  have nodup := ruledHighFiberCenters_nodup p frame source x nonnegative boundary sections
  change ((ruledHighFiberCenters p frame source x nonnegative boundary).map (m ∘ Prod.snd)).sum = _
  rw [← List.map_map]
  change (l.map m).sum = _
  rw [← ruledHighFiberCenters_toFinset p frame source x nonnegative boundary sections]
  change (l.map m).sum = ∑ c ∈ l.toFinset, m c
  let C := Fin source.edges.length ⊕ Fin p.labels.size
  have nodupMultiset : (l : Multiset C).Nodup := Multiset.coe_nodup.mpr (show l.Nodup from nodup)
  have vals : l.toFinset.val = (l : Multiset C) := by
    rw [← List.toFinset_coe, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nodupMultiset]
  rw [Finset.sum_eq_multiset_sum, vals]
  rfl

theorem ruledHighFiberCenters_length_le_two :
    (ruledHighFiberCenters p frame source x nonnegative boundary).length ≤ 2 :=
  List.length_filterMap_le _ _

theorem ruledHighFiberCenters_marks_of_two
    (a b : Fin 4 × (Fin source.edges.length ⊕ Fin p.labels.size))
    (two : ruledHighFiberCenters p frame source x nonnegative boundary = [a, b]) :
    a.1 = 1 ∧ b.1 = 3 := by
  unfold ruledHighFiberCenters at two
  cases h₁ : findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) 1 <;>
    cases h₃ : findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) 3 <;>
    simp [h₁, h₃] at two
  obtain ⟨rfl, rfl⟩ := two
  exact ⟨rfl, rfl⟩

/-- Two marked fibers provide at most two high centers when neither section has one. -/
theorem ruledHighCenters_card_le
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → findRuledCenterOnRay p frame source x nonnegative (fun j => (boundary j).1) u = none) :
    (ruledHighCenters p frame source x).card ≤ 2 := by
  rw [← ruledHighFiberCenters_length p frame source x nonnegative boundary sections]
  exact List.length_filterMap_le _ _

end

/-- The square-block exit bound in terms of the initial high centers and section multiplicities. -/
theorem ruledHighCenters_exit_bound
    (x : p.LatticeCoordinates) (nonnegative : ∀ c, 0 ≤ centerMultiplicity p source x c)
    (boundary : ∀ u, let b := (p.fan.gram p.labels.size).toBilin' x (p.boundaryClass u)
      0 ≤ b ∧ b ≤ 1)
    (toric : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' x (p.fan.toricBoundary p.labels.size u))
    (square : (p.fan.gram p.labels.size).toBilin' x x = 1)
    (canonical : (p.fan.gram p.labels.size).toBilin' p.canonicalClass x = -3)
    (sections : ∀ (u : Fin 4), u = 0 ∨ u = 2 → ∀ c, IsProperCenter p source c →
      OnBaseRay p source (frame.rays u) c →
        2 * centerMultiplicity p source x c ≤ (hirzebruchPathCoefficients p k frame source x).sectionCoeff)
    (hasHigh : (ruledHighCenters p frame source x).Nonempty) :
    let y := hirzebruchPathCoefficients p k frame source x
    let A := ruledHighCenters p frame source x
    let W := Multiset.largestSum (centerMultiplicitiesOnRay p source x (frame.rays (hirzebruchPositiveSectionRay k))) k
    2 * (y.fiberCoeff - W - ∑ c ∈ A, centerMultiplicity p source x c) <
      (2 - (A.card : ℤ)) * y.sectionCoeff := by
  let y := hirzebruchPathCoefficients p k frame source x
  let A := ruledHighCenters p frame source x
  let m := centerMultiplicity p source x
  let u := frame.rays (hirzebruchPositiveSectionRay k)
  let J := Finset.univ.filter (OnBaseRay p source u)
  have cardPositive := hirzebruchPathCoefficients_bounds p k frame source x square toric
  have high_fiber (c : Fin source.edges.length ⊕ Fin p.labels.size) (hc : c ∈ A) :=
    highCenter_on_fiber p frame source x nonnegative (fun u => (boundary u).1) sections c ((mem_ruledHighCenters p frame source x c).mp hc)
  have apart : Disjoint J A := by
    apply Finset.disjoint_left.mpr
    intro c hcJ hcA
    obtain ⟨i, rfl, v, hv, hi⟩ := high_fiber _ hcA
    have hj := (Finset.mem_filter.mp hcJ).2
    change p.labels[i] = source.rayPosition (frame.rays v) at hi
    change p.labels[i] = source.rayPosition u at hj
    have e : v = (2 : Fin 4) := frame.rays.injective (source.rayPosition_injective (hi.symm.trans hj))
    rcases hv with h | h
    · exact (by decide : (1 : Fin 4) ≠ 2) (h.symm.trans e)
    · exact (by decide : (3 : Fin 4) ≠ 2) (h.symm.trans e)
  have low (c : Fin source.edges.length ⊕ Fin p.labels.size) (hc : c ∉ A) : 2 * m c ≤ y.sectionCoeff :=
    le_of_not_gt (fun h => hc ((mem_ruledHighCenters p frame source x c).mpr h))
  have large (c : Fin source.edges.length ⊕ Fin p.labels.size) (hc : c ∈ A) :
      y.sectionCoeff < 2 * m c ∧ m c ≤ y.sectionCoeff := by
    obtain ⟨i, rfl, v, hv, hi⟩ := high_fiber c hc
    exact ⟨(mem_ruledHighCenters p frame source x (.inr i)).mp hc,
      ruledFiber_center_le_degree p frame source x nonnegative boundary v hv (.inr i) hi⟩
  have sectionBounds := onBaseRay_multiplicity_bounds p source x u (boundary _)
  have ySection := hirzebruchPathCoefficients_positive_pairing p k frame source x
  dsimp only at sectionBounds ySection
  rw [ySection] at sectionBounds
  have eqs := hirzebruchPathCoefficients_identities p k frame source x
    square canonical
  dsimp only at eqs
  rw [hirzebruchPathCoefficients_centers p frame source x] at eqs
  exact hirzebruch_exit_topSection J A m y.fiberCoeff y.sectionCoeff k cardPositive.1 cardPositive.2 apart hasHigh
    nonnegative low large sectionBounds.1 eqs.1 eqs.2

end ClusterFactorization.Descent
