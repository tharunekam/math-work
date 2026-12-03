import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference

namespace W07Niko

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- A path of maximum length in its ambient graph bounds both endpoint degrees. -/
theorem longest_path_start_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : G.Walk u v) (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length) :
    G.degree u ≤ P.length := by
  classical
  have hsub : G.neighborFinset u ⊆ P.support.toFinset.erase u := by
    intro w hw
    have hadj := (G.mem_neighborFinset u w).mp hw
    apply Finset.mem_erase.mpr
    refine ⟨hadj.ne.symm, List.mem_toFinset.mpr ?_⟩
    by_contra h
    have hs := hmax (P.cons hadj.symm) ((Walk.cons_isPath_iff hadj.symm P).mpr ⟨hP, h⟩)
    simp at hs
  have hc := Finset.card_le_card hsub
  have hu : u ∈ P.support.toFinset := List.mem_toFinset.mpr P.start_mem_support
  simpa [Finset.card_erase_of_mem hu, List.toFinset_card_of_nodup hP.support_nodup,
    Walk.length_support] using hc

theorem longest_path_end_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : G.Walk u v) (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length) :
    G.degree v ≤ P.length := by
  simpa using longest_path_start_degree P.reverse (P.isPath_reverse_iff.mpr hP)
    (fun Q hQ ↦ by simpa using hmax Q hQ)

/-- A rooted leg of a spreading, with the terminal vertex carried as part of the data. -/
structure Leg (G : SimpleGraph V) (base : V) where
  tip : V
  path : G.Walk base tip
  simple : path.IsPath

namespace Leg

def trivial (x : V) : Leg G x := ⟨x, .nil, .nil⟩

def extend (L : Leg G u) {w : V} (h : G.Adj L.tip w) (hw : w ∉ L.path.support) :
    Leg G u := ⟨w, L.path.concat h, L.simple.concat hw h⟩

end Leg

variable {I : Type*} {base : I → V}

structure Spreading (G : SimpleGraph V) (base : I → V) where
  leg : (i : I) → Leg G (base i)
  separate : ∀ ⦃i j : I⦄, i ≠ j → ∀ ⦃x : V⦄,
    x ∈ (leg i).path.support → x ∉ (leg j).path.support

namespace Spreading

def trivial (hb : Function.Injective base) : Spreading G base where
  leg i := Leg.trivial (base i)
  separate := by
    intro i j hne x hi hj
    have h₁ : x = base i := by simpa [Leg.trivial] using hi
    have h₂ : x = base j := by simpa [Leg.trivial] using hj
    exact hne (hb (h₁.symm.trans h₂))

noncomputable def active [Fintype I] (S : Spreading G base) : ℕ :=
  ∑ i, if (S.leg i).path.length = 0 then 0 else 1

noncomputable def total [Fintype I] (S : Spreading G base) : ℕ :=
  ∑ i, (S.leg i).path.length

def Extremal [Fintype I] (S : Spreading G base) : Prop :=
  (∀ T : Spreading G base, T.active ≤ S.active) ∧
    ∀ T : Spreading G base, T.active = S.active → T.total ≤ S.total

lemma active_le [Fintype I] (S : Spreading G base) : S.active ≤ Fintype.card I := by
  calc
    S.active ≤ ∑ _i : I, 1 := Finset.sum_le_sum (fun i _ ↦ by split <;> omega)
    _ = _ := by simp

lemma total_le [Fintype I] [Fintype V] (S : Spreading G base) :
    S.total ≤ Fintype.card I * Fintype.card V := by
  classical
  calc
    S.total ≤ ∑ _i : I, Fintype.card V := by
      apply Finset.sum_le_sum
      intro i _
      have h := Finset.card_le_univ (S.leg i).path.support.toFinset
      rw [List.toFinset_card_of_nodup (S.leg i).simple.support_nodup, Walk.length_support] at h
      omega
    _ = _ := by simp

lemma exists_extremal [Fintype I] [Fintype V] (hb : Function.Injective base) :
    ∃ S : Spreading G base, S.Extremal := by
  classical
  let A (n : ℕ) := ∃ S : Spreading G base, S.active = n
  let a := Nat.findGreatest A (Fintype.card I)
  let S₀ : Spreading G base := trivial hb
  obtain ⟨S₁, h₁⟩ : A a :=
    Nat.findGreatest_spec S₀.active_le (show A S₀.active from ⟨S₀, rfl⟩)
  let B (n : ℕ) := ∃ S : Spreading G base, S.active = a ∧ S.total = n
  let b := Nat.findGreatest B (Fintype.card I * Fintype.card V)
  obtain ⟨S, hS, hT⟩ : B b :=
    Nat.findGreatest_spec S₁.total_le (show B S₁.total from ⟨S₁, h₁, rfl⟩)
  refine ⟨S, ?_, ?_⟩
  · intro T
    rw [hS]
    exact Nat.le_findGreatest T.active_le (show A T.active from ⟨T, rfl⟩)
  · intro T h
    rw [hT]
    exact Nat.le_findGreatest T.total_le (show B T.total from ⟨T, h.trans hS, rfl⟩)

/-- Replace one disjoint leg, leaving all other legs unchanged. -/
noncomputable def replace [DecidableEq I] (S : Spreading G base) (i : I)
    (L : Leg G (base i)) (disj : ∀ j ≠ i, ∀ x ∈ L.path.support, x ∉ (S.leg j).path.support) :
    Spreading G base where
  leg := Function.update S.leg i L
  separate := by
    intro j k hjk x hj hk
    by_cases hji : j = i
    · subst j
      rw [Function.update_self] at hj
      rw [Function.update_of_ne hjk.symm] at hk
      exact disj k hjk.symm x hj hk
    · rw [Function.update_of_ne hji] at hj
      by_cases hki : k = i
      · subst k
        rw [Function.update_self] at hk
        exact disj j hji x hk hj
      · rw [Function.update_of_ne hki] at hk
        exact S.separate hjk hj hk

lemma replace_stat [Fintype I] [DecidableEq I] (S : Spreading G base) (i : I)
    (L : Leg G (base i)) (disj) (f : ℕ → ℕ) :
    (∑ j, f (((S.replace i L disj).leg j).path.length)) + f ((S.leg i).path.length) =
      (∑ j, f ((S.leg j).path.length)) + f L.path.length := by
  let T := S.replace i L disj
  change (∑ j, f ((T.leg j).path.length)) + _ = _ + _
  have eq : ∑ j ∈ Finset.univ.erase i, f ((T.leg j).path.length) =
      ∑ j ∈ Finset.univ.erase i, f ((S.leg j).path.length) := by
    apply Finset.sum_congr rfl
    intro j hj
    change f ((Function.update S.leg i L j).path.length) = _
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add _ (fun j ↦ f ((T.leg j).path.length)) (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j ↦ f ((S.leg j).path.length)) (Finset.mem_univ i), eq]
  change _ + f ((Function.update S.leg i L i).path.length) + _ = _
  rw [Function.update_self]
  omega

/-- Every neighbor of an extremal terminal lies on some leg of the spreading. -/
theorem neighbor_covered [Fintype I] (S : Spreading G base) (hS : S.Extremal)
    (i : I) {w : V} (h : G.Adj (S.leg i).tip w) :
    ∃ j, w ∈ (S.leg j).path.support := by
  classical
  by_contra! hw
  let L := (S.leg i).extend h (hw i)
  have disj : ∀ j ≠ i, ∀ x ∈ L.path.support, x ∉ (S.leg j).path.support := by
    intro j hji x hx hj
    have hx' : x ∈ (S.leg i).path.support ∨ x = w := by
      simpa [L, Leg.extend, Walk.support_concat] using hx
    rcases hx' with hxi | rfl
    · exact S.separate hji.symm hxi hj
    · exact hw j hj
  let T := S.replace i L disj
  have h₁ := S.replace_stat i L disj (fun n ↦ if n=0 then 0 else 1)
  change T.active + _ = S.active + _ at h₁
  have h₂ := S.replace_stat i L disj id
  change T.total + _ = S.total + _ at h₂
  have inc : L.path.length = (S.leg i).path.length + 1 := by simp [L, Leg.extend]
  rw [inc] at h₁ h₂
  simp only [id_eq, Nat.succ_ne_zero, ↓reduceIte] at h₁ h₂
  have ha := hS.1 T
  by_cases z : (S.leg i).path.length = 0
  · simp [z] at h₁
    omega
  · simp [z] at h₁
    have ht := hS.2 T (by omega)
    omega

def truncate (S : Spreading G base) (m : ℕ) : Spreading G base where
  leg i := ⟨_, (S.leg i).path.take m, (S.leg i).simple.take m⟩
  separate := by
    intro i j h x hx hy
    rw [Walk.support_take] at hx hy
    exact S.separate h (List.mem_of_mem_take hx) (List.mem_of_mem_take hy)

lemma trunc_active [Fintype I] (S : Spreading G base) : (S.truncate 1).active = S.active := by
  simp [active, truncate, Walk.take_length]

/-- Maximizing the number of nontrivial legs already saturates every trivial root. -/
lemma trivial_neighbor_covered [Fintype I] (S : Spreading G base)
    (hmax : ∀ T : Spreading G base, T.active ≤ S.active) (i : I)
    (hz : (S.leg i).path.length = 0) {w : V} (hadj : G.Adj (S.leg i).tip w) :
    ∃ j, w ∈ (S.leg j).path.support := by
  classical
  by_contra! hw
  let L := (S.leg i).extend hadj (hw i)
  have disj : ∀ j ≠ i, ∀ x ∈ L.path.support, x ∉ (S.leg j).path.support := by
    intro j hji x hx hj
    have hx' : x ∈ (S.leg i).path.support ∨ x = w := by
      simpa [L, Leg.extend, Walk.support_concat] using hx
    rcases hx' with hxi | rfl
    · exact S.separate hji.symm hxi hj
    · exact hw j hj
  let T := S.replace i L disj
  have h₁ := S.replace_stat i L disj (fun n ↦ if n=0 then 0 else 1)
  change T.active + _ = S.active + _ at h₁
  have inc : L.path.length = (S.leg i).path.length + 1 := by simp [L, Leg.extend]
  simp [inc, hz] at h₁
  have ha := hmax T
  omega

/-- Every neighbor of a trivial leg lies on a root or a first edge of the spreading. -/
lemma trivial_neighbor_mem_prefix [Fintype I] (S : Spreading G base) (hS : S.Extremal) (i : I)
    (hz : (S.leg i).path.length = 0) {w : V} (hadj : G.Adj (base i) w) :
    ∃ j, w ∈ ((S.leg j).path.take 1).support := by
  let T := S.truncate 1
  have hT : ∀ U : Spreading G base, U.active ≤ T.active := by
    intro U
    simpa [T, trunc_active] using hS.1 U
  have h0 : (T.leg i).path.length = 0 := by simp [T, truncate, Walk.take_length, hz]
  have ht : (T.leg i).tip = base i := by
    have eq := Walk.eq_of_length_eq_zero h0
    exact eq.symm
  exact T.trivial_neighbor_covered hT i h0 (by rw [ht]; exact hadj)

/-- Inside the leg of a neighbor of a trivial root, that neighbor is in the first edge. -/
lemma trivial_neighbor_own_prefix [Fintype I] (S : Spreading G base) (hS : S.Extremal)
    {i j : I} (hz : (S.leg i).path.length = 0) {w : V} (hw : w ∈ (S.leg j).path.support)
    (hadj : G.Adj (base i) w) : w ∈ ((S.leg j).path.take 1).support := by
  obtain ⟨k, hk⟩ := S.trivial_neighbor_mem_prefix hS i hz hadj
  by_cases eq : k = j
  · subst k
    exact hk
  · rw [Walk.support_take] at hk
    exact False.elim (S.separate eq (List.mem_of_mem_take hk) hw)

lemma mem_prefix_one {z : V} (Q : G.Walk u v) (h : z ∈ (Q.take 1).support) :
    z = u ∨ (z = Q.getVert 1 ∧ Q.length ≠ 0) := by
  cases Q with
  | nil =>
    rw [Walk.support_take] at h
    simpa using h
  | cons e T =>
    rw [Walk.support_take, Walk.support_cons] at h
    simp only [List.take_succ_cons, List.mem_cons] at h
    rcases h with rfl | ht
    · exact Or.inl rfl
    · cases T <;> simp_all

/-- The columns incident with a trivial base in the first-edge bipartite incidence count. -/
noncomputable def incidentLegs [Fintype I] (S : Spreading G base) (i : I) : Finset I := by
  classical
  exact Finset.univ.filter fun j ↦ (S.leg j).path.length ≠ 0 ∧
    G.Adj (base i) ((S.leg j).path.getVert 1)

lemma mem_incidentLegs [Fintype I] (S : Spreading G base) {i j : I} :
    j ∈ S.incidentLegs i ↔ (S.leg j).path.length ≠ 0 ∧ G.Adj (base i) ((S.leg j).path.getVert 1) := by
  classical
  simp [incidentLegs]

lemma trivial_degree [Fintype V] [Fintype I] [DecidableRel G.Adj]
    (S : Spreading G base) (hS : S.Extremal) (i : I) (hz : (S.leg i).path.length = 0) :
    G.degree (base i) ≤ (Fintype.card I - 1) + (S.incidentLegs i).card := by
  classical
  let R := (Finset.univ.erase i).image base
  let T := (S.incidentLegs i).image fun j ↦ (S.leg j).path.getVert 1
  have sub : G.neighborFinset (base i) ⊆ R ∪ T := by
    intro w hw
    have adj := (G.mem_neighborFinset (base i) w).mp hw
    obtain ⟨j, hj⟩ := S.trivial_neighbor_mem_prefix hS i hz adj
    rcases mem_prefix_one (S.leg j).path hj with h | ⟨h, hn⟩
    · have hji : j ≠ i := by
        intro eq
        subst j
        exact adj.ne h.symm
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, by simpa using hji, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j, S.mem_incidentLegs.mpr ⟨hn, h ▸ adj⟩, h.symm⟩)
  calc
    G.degree (base i) ≤ (R ∪ T).card := Finset.card_le_card sub
    _ ≤ R.card + T.card := Finset.card_union_le ..
    _ ≤ (Finset.univ.erase i).card + (S.incidentLegs i).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by simp

noncomputable def contacts (S : Spreading G base) (i j : I) : Finset V := by
  classical
  exact (S.leg j).path.support.toFinset.filter (G.Adj (S.leg i).tip)

lemma mem_contacts (S : Spreading G base) {i j : I} {x : V} :
    x ∈ S.contacts i j ↔ x ∈ (S.leg j).path.support ∧ G.Adj (S.leg i).tip x := by
  classical
  simp [contacts]

/-- A farthest contact in a foreign leg yields as many distinct steps as there are contacts. -/
lemma foreign_contact_route (S : Spreading G base) {i j : I} (hne : i ≠ j)
    (hn : (S.contacts i j).Nonempty) :
    ∃ Q : G.Walk (base j) (S.leg i).tip, Q.IsPath ∧ (S.contacts i j).card ≤ Q.length ∧
      ∀ x ∈ Q.support, x = (S.leg i).tip ∨ x ∈ (S.leg j).path.support := by
  classical
  let P := (S.leg j).path
  let R := fun k ↦ G.Adj (S.leg i).tip (P.getVert k)
  obtain ⟨w, hw⟩ := hn
  obtain ⟨hwP, hadj⟩ := S.mem_contacts.mp hw
  obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hwP
  let n := Nat.findGreatest R P.length
  have hnR : R n := Nat.findGreatest_spec hkl (by simpa only [R, P, hk] using hadj : R k)
  let T := P.take n
  have hcard : (S.contacts i j).card ≤ T.length + 1 := by
    have sub : S.contacts i j ⊆ T.support.toFinset := by
      intro x hx
      obtain ⟨hxP, hxa⟩ := S.mem_contacts.mp hx
      obtain ⟨l, hl, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hxP
      have hln : l ≤ n := Nat.le_findGreatest hle (by simpa only [R, P, hl] using hxa : R l)
      apply List.mem_toFinset.mpr
      have mm := T.getVert_mem_support l
      simpa [T, Walk.take_getVert, Nat.min_eq_right hln, P, hl] using mm
    have hc := Finset.card_le_card sub
    have hs : T.IsPath := (S.leg j).simple.take n
    rwa [List.toFinset_card_of_nodup hs.support_nodup, Walk.length_support] at hc
  have ht : (S.leg i).tip ∉ T.support := by
    intro hm
    rw [show T.support = P.support.take (n+1) from Walk.support_take ..] at hm
    exact S.separate hne (S.leg i).path.end_mem_support (List.mem_of_mem_take hm)
  refine ⟨T.concat hnR.symm, ((S.leg j).simple.take n).concat ht _, ?_, ?_⟩
  · simpa using hcard
  · intro x hx
    rw [Walk.support_concat] at hx
    rcases List.mem_append.mp hx with hx | hx
    · apply Or.inr
      rw [show T.support = P.support.take (n+1) from Walk.support_take ..] at hx
      exact List.mem_of_mem_take hx
    · exact Or.inl (by simpa using hx)

lemma own_contacts_card (S : Spreading G base) (i : I) :
    (S.contacts i i).card ≤ (S.leg i).path.length := by
  classical
  let L := S.leg i
  have sub : S.contacts i i ⊆ L.path.support.toFinset.erase L.tip := by
    intro w hw
    obtain ⟨h₁, h₂⟩ := S.mem_contacts.mp hw
    exact Finset.mem_erase.mpr ⟨h₂.ne.symm, List.mem_toFinset.mpr h₁⟩
  have hm : L.tip ∈ L.path.support.toFinset := List.mem_toFinset.mpr L.path.end_mem_support
  have hc := Finset.card_le_card sub
  simpa [Finset.card_erase_of_mem hm, List.toFinset_card_of_nodup L.simple.support_nodup,
    Walk.length_support, L] using hc

lemma degree_eq_sum_contacts [Fintype V] [Fintype I] [DecidableRel G.Adj]
    (S : Spreading G base) (hS : S.Extremal) (i : I) :
    G.degree (S.leg i).tip = ∑ j, (S.contacts i j).card := by
  classical
  have ht : G.neighborFinset (S.leg i).tip = Finset.univ.biUnion (S.contacts i) := by
    ext x
    rw [G.mem_neighborFinset, Finset.mem_biUnion]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := S.neighbor_covered hS i h
      exact ⟨j, Finset.mem_univ j, S.mem_contacts.mpr ⟨hj, h⟩⟩
    · rintro ⟨j, -, hj⟩
      exact (S.mem_contacts.mp hj).2
  change (G.neighborFinset (S.leg i).tip).card = _
  rw [ht, Finset.card_biUnion]
  intro j _ k _ hjk
  exact Finset.disjoint_left.mpr fun _ hj hk ↦
    S.separate hjk (S.mem_contacts.mp hj).1 (S.mem_contacts.mp hk).1

end Spreading

lemma path_append_one_intersection {x y z : V} {Q : G.Walk x y} {R : G.Walk y z}
    (hQ : Q.IsPath) (hR : R.IsPath)
    (meet : ∀ w ∈ Q.support, w ∈ R.support → w = y) : (Q.append R).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append, List.nodup_append']
  refine ⟨hQ.support_nodup, hR.support_nodup.tail, ?_⟩
  intro w hw hw'
  have hy : w = y := meet w hw (List.mem_of_mem_tail hw')
  have nd := hR.support_nodup
  rw [← R.cons_tail_support, List.nodup_cons] at nd
  exact nd.1 (hy ▸ hw')

end W07Niko
