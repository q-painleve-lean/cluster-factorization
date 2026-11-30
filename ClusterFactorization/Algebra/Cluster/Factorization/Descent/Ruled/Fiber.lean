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

namespace ClusterFactorization.Boundary.SynchronizedInput

open Descent

variable (s : SynchronizedInput) {k : ℕ} {base : Fan}
  (frame : Fan.FrameChange (hirzebruchFan k) base)
  (source : Fan.StarPath base s.sourceSide.target.shape.fan)
  (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)

section Endpoints

variable {s}

/-- Both endpoint positions of a proper corner belong to the marked ruled base. -/
private theorem properCorner_markedEnds {i : Fin source.edges.length}
    (proper : IsProperCenter s.sourceSide.target.shape source (.inl i)) :
    ∃ j : Fin 4, ∀ u : Fin 4,
      OnBaseRay s.sourceSide.target.shape source (frame.rays u) (.inl i) ↔ u = j ∨ u = finRotate 4 j := by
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
    (proper : IsProperCenter s.sourceSide.target.shape source (.inl i)) :
    ∃ u : Fin 4, (u = 1 ∨ u = 3) ∧ OnBaseRay s.sourceSide.target.shape source (frame.rays u) (.inl i) := by
  obtain ⟨j, incidence⟩ := properCorner_markedEnds frame source proper
  have ends : ∀ j : Fin 4, (j = 1 ∨ j = 3) ∨ (finRotate 4 j = 1 ∨ finRotate 4 j = 3) := by decide
  rcases ends j with first | next
  · exact ⟨j, first, (incidence j).2 (Or.inl rfl)⟩
  · exact ⟨finRotate 4 j, next, (incidence _).2 (Or.inr rfl)⟩

/-- A proper corner cannot lie on the two opposite marked sections. -/
theorem properCorner_not_bothSections {i : Fin source.edges.length}
    (proper : IsProperCenter s.sourceSide.target.shape source (.inl i))
    (first : OnBaseRay s.sourceSide.target.shape source (frame.rays (0 : Fin 4)) (.inl i))
    (second : OnBaseRay s.sourceSide.target.shape source (frame.rays (2 : Fin 4)) (.inl i)) : False := by
  obtain ⟨j, incidence⟩ := properCorner_markedEnds frame source proper
  have impossible : ∀ j : Fin 4, ¬ ((0 = j ∨ 0 = finRotate 4 j) ∧ (2 = j ∨ 2 = finRotate 4 j)) := by decide
  exact impossible j ⟨(incidence 0).1 first, (incidence 2).1 second⟩

/-- Centers incident to the opposite marked sections are distinct. -/
theorem oppositeSections_distinct (c d : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.sourceSide.target.shape source c)
    (first : OnBaseRay s.sourceSide.target.shape source (frame.rays (0 : Fin 4)) c)
    (second : OnBaseRay s.sourceSide.target.shape source (frame.rays (2 : Fin 4)) d) : c ≠ d := by
  intro same
  subst d
  cases c with
  | inl i => exact properCorner_not_bothSections frame source proper first second
  | inr i =>
    have h : (0 : Fin 4) = 2 := frame.rays.injective
      (source.rayPosition_injective ((show s.sourceSide.target.shape.labels[i] =
        source.rayPosition (frame.rays (0 : Fin 4)) from first).symm.trans second))
    exact (by decide : (0 : Fin 4) ≠ 2) h

private theorem properCorner_on_section {i : Fin source.edges.length}
    (proper : IsProperCenter s.sourceSide.target.shape source (.inl i)) :
    ∃ u : Fin 4, (u = 0 ∨ u = 2) ∧ OnBaseRay s.sourceSide.target.shape source (frame.rays u) (.inl i) := by
  obtain ⟨j, incidence⟩ := properCorner_markedEnds frame source proper
  have ends : ∀ j : Fin 4, (j = 0 ∨ j = 2) ∨ (finRotate 4 j = 0 ∨ finRotate 4 j = 2) := by decide
  rcases ends j with first | next
  · exact ⟨j, first, (incidence j).2 (Or.inl rfl)⟩
  · exact ⟨finRotate 4 j, next, (incidence _).2 (Or.inr rfl)⟩

end Endpoints

/-- If both sections have no high proper center, every high center is an interior
label on a base fiber. -/
theorem highCenter_on_fiber
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findRuledCenterOnRay frame source target u = none)
    (c : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size)
    (high : (s.ruledCoefficients frame source target).sectionCoeff <
      2 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c) :
    ∃ i : Fin s.sourceSide.target.shape.labels.size, c = .inr i ∧
      ∃ u : Fin 4, (u = 1 ∨ u = 3) ∧ OnBaseRay s.sourceSide.target.shape source (frame.rays u) (.inr i) := by
  have noHigh (u : Fin 4) (hu : u = 0 ∨ u = 2) :=
    (s.findRuledCenterOnRay_none_iff frame source target u).mp (sections u hu)
  rcases s.high_properLabel_or_corner target source 2
      (s.ruledCoefficients frame source target).sectionCoeff (by decide) c high with
      ⟨⟨i, rfl⟩, proper⟩ | ⟨j, proper, large⟩
  · refine ⟨i, rfl, ?_⟩
    have noncorner := proper
    change ∀ j, s.sourceSide.target.shape.labels[i] ≠ source.cornerPosition j at noncorner
    rcases source.rayPosition_or_cornerPosition s.sourceSide.target.shape.labels[i] with ⟨ray, hray⟩ | ⟨j, hj⟩
    · let u : Fin 4 := frame.rays.symm ray
      have hu : frame.rays u = ray := frame.rays.apply_symm_apply ray
      have incidence : OnBaseRay s.sourceSide.target.shape source (frame.rays u) (.inr i) := by
        change s.sourceSide.target.shape.labels[i] = source.rayPosition (frame.rays u)
        rw [hu, hray]
      have four : ∀ u : Fin 4, (u = 0 ∨ u = 2) ∨ (u = 1 ∨ u = 3) := by decide
      rcases four u with h | h
      · exact (not_lt_of_ge (noHigh u h (.inr i) proper incidence) high).elim
      · exact ⟨u, h, incidence⟩
    · exact (noncorner j hj.symm).elim
  · obtain ⟨u, hu, incidence⟩ := properCorner_on_section frame source proper
    exact (not_lt_of_ge (noHigh u hu (.inl j) proper incidence) large).elim

/-- A set of centers on either marked fiber has total multiplicity at most the fiber degree. -/
theorem ruledFiber_multiplicity_le (u : Fin 4) (hu : u = 1 ∨ u = 3)
    (centers : Finset (Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size))
    (incident : ∀ c ∈ centers, OnBaseRay s.sourceSide.target.shape source (frame.rays u) c) :
    (∑ c ∈ centers, centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c) ≤
      (s.ruledCoefficients frame source target).sectionCoeff := by
  let p := s.sourceSide.target.shape
  have htoric : base.toricBoundary p.labels.size (frame.rays u) =
      base.toricBoundary p.labels.size (frame.rays (hirzebruchFiberRay k)) := by
    rcases hu with rfl | rfl
    · have h := congrArg (frame.coordinates p.labels.size) (hirzebruchFiber_eq_next k p.labels.size)
      rw [frame.coordinates_toricBoundary, frame.coordinates_toricBoundary] at h
      exact h
    · rfl
  have bound := s.onBaseRay_multiplicity_le target source (frame.rays u) centers incident
  dsimp only at bound
  change _ ≤ (p.fan.gram p.labels.size).toBilin' (s.goalClass target) (source.pullback p.labels.size _) at bound
  rw [htoric, (s.ruledCoefficients_pairings frame source target).1] at bound
  exact bound

/-- Each center on a marked fiber has multiplicity at most the fiber degree. -/
theorem ruledFiber_center_le_degree (u : Fin 4) (hu : u = 1 ∨ u = 3)
    (c : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size)
    (incident : OnBaseRay s.sourceSide.target.shape source (frame.rays u) c) :
    centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c ≤
      (s.ruledCoefficients frame source target).sectionCoeff := by
  have bound := s.ruledFiber_multiplicity_le frame source target u hu {c} (fun j hj => by
    obtain rfl : j = c := Finset.mem_singleton.mp hj
    exact incident)
  simpa only [Finset.sum_singleton] using bound

/-- Two distinct centers on a marked fiber have combined multiplicity at most its degree. -/
theorem ruledFiber_pair_multiplicity_le (u : Fin 4) (hu : u = 1 ∨ u = 3)
    {c d : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size}
    (different : c ≠ d)
    (hc : OnBaseRay s.sourceSide.target.shape source (frame.rays u) c)
    (hd : OnBaseRay s.sourceSide.target.shape source (frame.rays u) d) :
    centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c +
      centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) d ≤
      (s.ruledCoefficients frame source target).sectionCoeff := by
  have bound := s.ruledFiber_multiplicity_le frame source target u hu {c, d} (by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hc
    · exact hd)
  rwa [Finset.sum_pair different] at bound

/-- Two distinct centers on the same fiber cannot both exceed half of its degree. -/
theorem ruledFiber_high_unique (u : Fin 4) (hu : u = 1 ∨ u = 3)
    {c d : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size}
    (hc : OnBaseRay s.sourceSide.target.shape source (frame.rays u) c)
    (hd : OnBaseRay s.sourceSide.target.shape source (frame.rays u) d)
    (high_c : (s.ruledCoefficients frame source target).sectionCoeff <
      2 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c)
    (high_d : (s.ruledCoefficients frame source target).sectionCoeff <
      2 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) d) : c = d := by
  by_contra different
  have bound := s.ruledFiber_pair_multiplicity_le frame source target u hu different hc hd
  omega

section Opposite

variable {s}

/-- Two proper centers with combined weight above the fiber degree cannot meet the same marked fiber. -/
theorem oppositeSections_not_sameFiber
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (c d : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.sourceSide.target.shape source c)
    (first : OnBaseRay s.sourceSide.target.shape source (frame.rays (0 : Fin 4)) c)
    (second : OnBaseRay s.sourceSide.target.shape source (frame.rays (2 : Fin 4)) d)
    (excess : (s.ruledCoefficients frame source target).sectionCoeff <
      centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c +
        centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) d)
    (u : Fin 4) (fiber : u = 1 ∨ u = 3)
    (cOnFiber : OnBaseRay s.sourceSide.target.shape source (frame.rays u) c) :
    ¬ OnBaseRay s.sourceSide.target.shape source (frame.rays u) d := by
  intro dOnFiber
  exact (not_lt_of_ge (s.ruledFiber_pair_multiplicity_le frame source target u fiber
    (oppositeSections_distinct frame source c d proper first second) cOnFiber dOnFiber)) excess

end Opposite

/-- The centers whose multiplicities strictly exceed half the fiber degree. -/
def ruledHighCenters : Finset (Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size) :=
  Finset.univ.filter (fun c => (s.ruledCoefficients frame source target).sectionCoeff <
     2 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c)

@[simp] theorem mem_ruledHighCenters
    (c : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size) :
    c ∈ s.ruledHighCenters frame source target ↔ (s.ruledCoefficients frame source target).sectionCoeff <
      2 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c := by
  simp [ruledHighCenters]

/-- One high proper center per marked fiber, in marked fiber order. -/
def ruledHighFiberCenters : List (Fin 4 × (Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size)) :=
  ([1, 3] : List (Fin 4)).filterMap (fun u =>
    (s.findRuledCenterOnRay frame source target u).map (fun c => (u, c.val)))

/-- Uniqueness on a fiber identifies the output of the existing proper-center search. -/
theorem findRuledCenterOnFiber_value (u : Fin 4) (fiber : u = 1 ∨ u = 3)
    (c : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.sourceSide.target.shape source c)
    (onRay : OnBaseRay s.sourceSide.target.shape source (frame.rays u) c)
    (high : (s.ruledCoefficients frame source target).sectionCoeff <
      2 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c) :
    (s.findRuledCenterOnRay frame source target u).map Subtype.val = some c := by
  cases search : s.findRuledCenterOnRay frame source target u with
  | none =>
    exact (not_lt_of_ge ((s.findRuledCenterOnRay_none_iff frame source target u).mp search c proper onRay) high).elim
  | some chosen =>
    have eq := s.ruledFiber_high_unique frame source target u fiber chosen.property.2 onRay
      chosen.property.1.2 high
    simp only [Option.map_some, eq]

/-- The finite fiber searches give exactly the high proper centers on those two fibers. -/
theorem mem_ruledHighFiberCenters (u : Fin 4)
    (c : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size) :
    (u, c) ∈ s.ruledHighFiberCenters frame source target ↔
      (u = 1 ∨ u = 3) ∧ IsProperCenter s.sourceSide.target.shape source c ∧
        OnBaseRay s.sourceSide.target.shape source (frame.rays u) c ∧
        c ∈ s.ruledHighCenters frame source target := by
  unfold ruledHighFiberCenters
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, found⟩
    cases search : s.findRuledCenterOnRay frame source target v with
    | none => simp [search] at found
    | some chosen =>
      simp only [search, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨by simpa using hv, chosen.property.1.1, chosen.property.2,
        (s.mem_ruledHighCenters frame source target _).mpr chosen.property.1.2⟩
  · rintro ⟨fiber, proper, onRay, mem⟩
    have high := (s.mem_ruledHighCenters frame source target c).mp mem
    refine ⟨u, by simpa using fiber, ?_⟩
    simpa only [Option.map_map, Function.comp_def, Option.map_some] using
      congrArg (Option.map (fun j => (u, j)))
        (s.findRuledCenterOnFiber_value frame source target u fiber c proper onRay high)

/-- When the sections contain no high proper center, the fiber searches enumerate all high centers. -/
theorem ruledHighFiberCenters_toFinset
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findRuledCenterOnRay frame source target u = none) :
    ((s.ruledHighFiberCenters frame source target).map Prod.snd).toFinset =
      s.ruledHighCenters frame source target := by
  ext c
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨u, c'⟩, hc, rfl⟩
    exact ((s.mem_ruledHighFiberCenters frame source target u c').mp hc).2.2.2
  · intro hc
    have high := (s.mem_ruledHighCenters frame source target c).mp hc
    obtain ⟨i, rfl, u, fiber, onRay⟩ := s.highCenter_on_fiber frame source target sections c high
    exact ⟨(u, .inr i), (s.mem_ruledHighFiberCenters frame source target _ _).mpr
      ⟨fiber, onRay.label_proper, onRay, hc⟩, rfl⟩

/-- The two searches cannot emit the same initial center. -/
theorem ruledHighFiberCenters_nodup
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findRuledCenterOnRay frame source target u = none) :
    ((s.ruledHighFiberCenters frame source target).map Prod.snd).Nodup := by
  unfold ruledHighFiberCenters
  cases one : s.findRuledCenterOnRay frame source target 1 with
  | none =>
    cases three : s.findRuledCenterOnRay frame source target 3 <;> simp [one, three]
  | some x =>
    cases three : s.findRuledCenterOnRay frame source target 3 with
    | none => simp [one, three]
    | some y =>
      have different : x.val ≠ y.val := by
        intro eq
        let p := s.sourceSide.target.shape
        have hx := x.property.2
        have hy : OnBaseRay p source (frame.rays (3 : Fin 4)) x.val := eq ▸ y.property.2
        obtain ⟨i, label, _, _, _⟩ := s.highCenter_on_fiber frame source target sections x.val x.property.1.2
        rw [label] at hx hy
        change p.labels[i] = source.rayPosition (frame.rays (1 : Fin 4)) at hx
        change p.labels[i] = source.rayPosition (frame.rays (3 : Fin 4)) at hy
        have same : (1 : Fin 4) = 3 := frame.rays.injective (source.rayPosition_injective (hx.symm.trans hy))
        exact (by decide : (1 : Fin 4) ≠ 3) same
      simpa [one, three] using different

/-- The number of tracked fibers equals the number of high centers in the initial state. -/
theorem ruledHighFiberCenters_length
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findRuledCenterOnRay frame source target u = none) :
    (s.ruledHighFiberCenters frame source target).length = (s.ruledHighCenters frame source target).card := by
  rw [← s.ruledHighFiberCenters_toFinset frame source target sections,
    List.toFinset_card_of_nodup (s.ruledHighFiberCenters_nodup frame source target sections), List.length_map]

/-- The sum over tracked results equals the initial sum over high centers. -/
theorem ruledHighFiberCenters_sum
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findRuledCenterOnRay frame source target u = none)
    (m : (Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size) → ℤ) :
    ((s.ruledHighFiberCenters frame source target).map (m ∘ Prod.snd)).sum =
      ∑ c ∈ s.ruledHighCenters frame source target, m c := by
  let l := (s.ruledHighFiberCenters frame source target).map Prod.snd
  have nodup := s.ruledHighFiberCenters_nodup frame source target sections
  change ((s.ruledHighFiberCenters frame source target).map (m ∘ Prod.snd)).sum = _
  rw [← List.map_map]
  change (l.map m).sum = _
  rw [← s.ruledHighFiberCenters_toFinset frame source target sections]
  change (l.map m).sum = ∑ c ∈ l.toFinset, m c
  let C := Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size
  have nodupMultiset : (l : Multiset C).Nodup := Multiset.coe_nodup.mpr (show l.Nodup from nodup)
  have vals : l.toFinset.val = (l : Multiset C) := by
    rw [← List.toFinset_coe, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nodupMultiset]
  rw [Finset.sum_eq_multiset_sum, vals]
  rfl

theorem ruledHighFiberCenters_length_le_two :
    (s.ruledHighFiberCenters frame source target).length ≤ 2 :=
  List.length_filterMap_le _ _

theorem ruledHighFiberCenters_marks_of_two
    (a b : Fin 4 × (Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size))
    (two : s.ruledHighFiberCenters frame source target = [a, b]) :
    a.1 = 1 ∧ b.1 = 3 := by
  unfold ruledHighFiberCenters at two
  cases h₁ : s.findRuledCenterOnRay frame source target 1 <;>
    cases h₃ : s.findRuledCenterOnRay frame source target 3 <;>
    simp [h₁, h₃] at two
  obtain ⟨rfl, rfl⟩ := two
  exact ⟨rfl, rfl⟩

/-- Two marked fibers provide at most two high centers when neither section has one. -/
theorem ruledHighCenters_card_le
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findRuledCenterOnRay frame source target u = none) :
    (s.ruledHighCenters frame source target).card ≤ 2 := by
  rw [← s.ruledHighFiberCenters_length frame source target sections]
  exact List.length_filterMap_le _ _

/-- The square-block exit bound in terms of the initial high centers and section multiplicities. -/
theorem ruledHighCenters_exit_bound
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findRuledCenterOnRay frame source target u = none)
    (hasHigh : (s.ruledHighCenters frame source target).Nonempty) :
    let p := s.sourceSide.target.shape
    let x := s.goalClass target
    let y := s.ruledCoefficients frame source target
    let A := s.ruledHighCenters frame source target
    let W := largestSum (centerMultiplicitiesOnRay p source x (frame.rays (hirzebruchPositiveSectionRay k))) k
    2 * (y.fiberCoeff - W - ∑ c ∈ A, centerMultiplicity p source x c) <
      (2 - (A.card : ℤ)) * y.sectionCoeff := by
  let p := s.sourceSide.target.shape
  let x := s.goalClass target
  let y := s.ruledCoefficients frame source target
  let A := s.ruledHighCenters frame source target
  let m := centerMultiplicity p source x
  let u := frame.rays (hirzebruchPositiveSectionRay k)
  let J := Finset.univ.filter (OnBaseRay p source u)
  have cardPositive := s.ruledCoefficients_bounds frame source target
  have high_fiber (c : Fin source.edges.length ⊕ Fin p.labels.size) (hc : c ∈ A) :=
    s.highCenter_on_fiber frame source target sections c ((s.mem_ruledHighCenters frame source target c).mp hc)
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
    le_of_not_gt (fun h => hc ((s.mem_ruledHighCenters frame source target c).mpr h))
  have large (c : Fin source.edges.length ⊕ Fin p.labels.size) (hc : c ∈ A) :
      y.sectionCoeff < 2 * m c ∧ m c ≤ y.sectionCoeff := by
    obtain ⟨i, rfl, v, hv, hi⟩ := high_fiber c hc
    exact ⟨(s.mem_ruledHighCenters frame source target (.inr i)).mp hc,
      s.ruledFiber_center_le_degree frame source target v hv (.inr i) hi⟩
  have sectionBounds := s.onBaseRay_multiplicity_bounds target source u
  have ySection := hirzebruchPathCoefficients_positive_pairing p k frame source x
  dsimp only at sectionBounds ySection
  rw [ySection] at sectionBounds
  have eqs := hirzebruchPathCoefficients_identities p k frame source x
    (s.goalClass_square target) (s.goalClass_canonical target)
  dsimp only at eqs
  rw [hirzebruchPathCoefficients_centers p frame source x] at eqs
  exact hirzebruch_exit_topSection J A m y.fiberCoeff y.sectionCoeff k cardPositive.1 cardPositive.2 apart hasHigh
    (s.centerMultiplicity_nonnegative target source) low large sectionBounds.1 eqs.1 eqs.2

end ClusterFactorization.Boundary.SynchronizedInput
