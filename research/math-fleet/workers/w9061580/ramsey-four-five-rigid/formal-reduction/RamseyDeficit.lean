import Mathlib

namespace OMA.Ramsey24Board

abbrev Vertex := Fin 24
abbrev Board := Vertex → Vertex → Bool

def adjacentTo (b : Board) (v : Vertex) : Finset Vertex :=
  Finset.univ.filter (fun w => b v w = true)

def pairRows (b : Board) : Finset (Finset Vertex) :=
  (Finset.univ.powersetCard 2).filter
    (fun s => ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i j = true)

def rowEdges (b : Board) (v : Vertex) : Finset (Finset Vertex) :=
  (pairRows b).filter (· ⊆ adjacentTo b v)

structure Admissible (b : Board) : Prop where
  sym : ∀ i j, b i j = b j i
  diagonal : ∀ i, b i i = false
  noFour : ∀ s : Finset Vertex, s.card = 4 →
    ¬ (s : Set Vertex).Pairwise (fun i j => b i j = true)
  noIndependentFive : ∀ s : Finset Vertex, s.card = 5 →
    ¬ (s : Set Vertex).Pairwise (fun i j => b i j = false)
  degree : ∀ v, (adjacentTo b v).card = 10
  triangles : ∀ v, (rowEdges b v).card = 15

def fromGraph (G : SimpleGraph Vertex) [DecidableRel G.Adj] : Board :=
  fun i j => decide (G.Adj i j)

theorem adjacentTo_fromGraph (G : SimpleGraph Vertex) [DecidableRel G.Adj] (v : Vertex) :
    adjacentTo (fromGraph G) v = G.neighborFinset v := by
  ext y
  simp [adjacentTo, fromGraph]

theorem pairRows_fromGraph (G : SimpleGraph Vertex) [DecidableRel G.Adj] :
    pairRows (fromGraph G) = G.cliqueFinset 2 := by
  ext s
  rw [SimpleGraph.mem_cliqueFinset_iff]
  simp only [pairRows, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, fromGraph, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, hp⟩
    refine ⟨?_, hc⟩
    intro i hi j hj hij
    exact hp i hi j hj hij
  · intro hs
    exact ⟨hs.card_eq, fun i hi j hj hij => hs.isClique hi hj hij⟩

theorem rowEdges_fromGraph (G : SimpleGraph Vertex) [DecidableRel G.Adj] (v : Vertex) :
    rowEdges (fromGraph G) v = (G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v) := by
  simp only [rowEdges, pairRows_fromGraph, adjacentTo_fromGraph]

def RegisteredStatement : Prop := ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v)).card = 15) →
  False

theorem fromGraph_admissible (G : SimpleGraph Vertex) [DecidableRel G.Adj]
    (hk : G.CliqueFree 4) (hi : Gᶜ.CliqueFree 5)
    (hl : ∀ v, G.degree v = 10 ∧
      ((G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v)).card = 15) :
    Admissible (fromGraph G) := by
  constructor
  · intro i j
    by_cases hij : G.Adj i j
    · have hji := hij.symm
      simp [fromGraph, hij, hji]
    · have hji : ¬ G.Adj j i := fun h => hij h.symm
      simp [fromGraph, hij, hji]
  · intro i
    simp [fromGraph]
  · intro s hc hp
    apply hk s
    refine ⟨?_, hc⟩
    intro i hI j hJ hij
    simpa [fromGraph] using hp hI hJ hij
  · intro s hc hp
    apply hi s
    refine ⟨?_, hc⟩
    intro i hI j hJ hij
    apply (G.compl_adj i j).2
    exact ⟨hij, by simpa [fromGraph] using hp hI hJ hij⟩
  · intro v
    rw [adjacentTo_fromGraph, G.card_neighborFinset_eq_degree]
    exact (hl v).1
  · intro v
    rw [rowEdges_fromGraph]
    exact (hl v).2

theorem target_of_board_exclusion (exclude : ∀ b, Admissible b → False) : RegisteredStatement := by
  intro G inst hk hi hl
  exact exclude _ (fromGraph_admissible G hk hi hl)

end OMA.Ramsey24Board


namespace OMA.Ramsey24Deficit

abbrev V := Fin 24
abbrev Ar := V → V → ℤ
def pairTotal (f : Ar) : ℤ := ∑ x, ∑ y, f x y
def tripleTotal (f : V → V → V → ℤ) : ℤ := ∑ x, ∑ y, ∑ z, f x y z
def common (a : Ar) (x y : V) : ℤ := ∑ z, a x z * a y z
def triangle (a : Ar) (x y z : V) : ℤ := a x y * (a x z * a y z)
def energy (a : Ar) : ℤ := pairTotal (fun x y => a x y * (common a x y)^2)
def variance (a : Ar) (x : V) : ℤ := ∑ y, a x y * (common a x y - 3)^2
def avoided (a : Ar) (x y z : V) : ℤ := ∑ w, (1-a x w)*(1-a y w)*(1-a z w)
def localOrdered (a : Ar) (w : V) : ℤ :=
  tripleTotal (fun x y z => triangle a x y z * ((1-a x w)*(1-a y w)*(1-a z w)))
def deficit (a : Ar) (w : V) : ℤ := 2*localOrdered a w - 180 - 6*variance a w

private theorem triple_rotate (f : V → V → V → ℤ) :
    tripleTotal f = tripleTotal (fun x y z => f z x y) := by
  change (∑ x, ∑ y, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x, f x y z
  calc
    _ = ∑ y, ∑ x, ∑ z, f x y z := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm

private theorem triangle_rotate (a : Ar) (sym : ∀ x y, a x y = a y x) (x y z : V) :
    triangle a z x y = triangle a x y z := by
  unfold triangle
  rw [sym z x, sym z y]
  ring

private theorem weighted_rotate (a : Ar) (sym : ∀ x y, a x y = a y x)
    (f : V → V → V → ℤ) :
    tripleTotal (fun x y z => triangle a x y z * f x y z) =
    tripleTotal (fun x y z => triangle a x y z * f z x y) := by
  calc
    _ = tripleTotal (fun x y z => triangle a z x y * f z x y) := triple_rotate _
    _ = _ := by
      apply congrArg tripleTotal
      funext x y z
      rw [triangle_rotate a sym]

private theorem weighted_first (a : Ar) :
    tripleTotal (fun x y z => triangle a x y z * common a x y) = energy a := by
  unfold tripleTotal energy pairTotal
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = (a x y * common a x y) * (∑ z, a x z * a y z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      unfold triangle
      ring
    _ = _ := by change (a x y * common a x y) * common a x y = _; ring

private theorem first_moment (a : Ar) :
    pairTotal (fun x y => a x y * common a x y) = tripleTotal (triangle a) := by
  simp [pairTotal, tripleTotal, common, triangle, Finset.mul_sum]

private theorem avoided_expansion (a : Ar) (deg : ∀ x, ∑ z, a x z = 10) (x y z : V) :
    avoided a x y z = common a x y + common a y z + common a z x - 6 -
      ∑ w, a x w * a y w * a z w := by
  unfold avoided
  calc
    _ = ∑ w, ((1:ℤ) - a x w - a y w - a z w + a x w*a y w +
                    a y w*a z w + a z w*a x w - a x w*a y w*a z w) := by
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, deg]
      change ((∑ _ : V, (1:ℤ)) - 10 - 10 - 10 + common a x y +
        common a y z + common a z x - _) = _
      norm_num [V]
      <;> ring

private theorem triple_add (f g : V → V → V → ℤ) :
    tripleTotal (fun x y z => f x y z + g x y z) = tripleTotal f + tripleTotal g := by
  simp [tripleTotal, Finset.sum_add_distrib]

private theorem triple_sub (f g : V → V → V → ℤ) :
    tripleTotal (fun x y z => f x y z - g x y z) = tripleTotal f - tripleTotal g := by
  simp [tripleTotal, Finset.sum_sub_distrib]

private theorem triple_smul (n : ℤ) (f : V → V → V → ℤ) :
    tripleTotal (fun x y z => n*f x y z) = n*tripleTotal f := by
  simp [tripleTotal, Finset.mul_sum]

private theorem sum_triples (f : V → V → V → V → ℤ) :
    (∑ w, tripleTotal (f w)) = tripleTotal (fun x y z => ∑ w, f w x y z) := by
  unfold tripleTotal
  calc
    _ = ∑ x, ∑ w, ∑ y, ∑ z, f w x y z := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ w, ∑ z, f w x y z := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm

structure MomentLaws (a : Ar) : Prop where
  sym : ∀ x y, a x y = a y x
  degree : ∀ x, ∑ z, a x z = 10
  triangles : ∀ x, ∑ y, ∑ z, triangle a x y z = 30
  noFour : ∀ x y z w, triangle a x y z * (a x w * a y w * a z w) = 0

private theorem triangle_mass (a : Ar) (h : MomentLaws a) :
    tripleTotal (triangle a) = 720 := by
  norm_num [tripleTotal, h.triangles, V]

theorem ordered_avoided_mass (a : Ar) (h : MomentLaws a) :
    (∑ w, localOrdered a w) = 3*energy a - 4320 := by
  have point (x y z : V) :
      triangle a x y z * avoided a x y z =
        (triangle a x y z*common a x y + triangle a x y z*common a y z +
           triangle a x y z*common a z x) - 6*triangle a x y z := by
    have zero : triangle a x y z * (∑ w, a x w*a y w*a z w) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun w _ => h.noFour x y z w
    rw [avoided_expansion a h.degree]
    linear_combination -zero
  have q1 := weighted_first a
  have q2 : tripleTotal (fun x y z => triangle a x y z*common a y z) = energy a :=
    (weighted_rotate a h.sym (fun _ y z => common a y z)).trans q1
  have q3 : tripleTotal (fun x y z => triangle a x y z*common a z x) = energy a :=
    (weighted_rotate a h.sym (fun x _ z => common a z x)).trans q2
  calc
    _ = tripleTotal (fun x y z => triangle a x y z * avoided a x y z) := by
      unfold localOrdered
      rw [sum_triples]
      apply congrArg tripleTotal
      funext x y z
      simp [avoided, Finset.mul_sum]
    _ = tripleTotal (fun x y z => (triangle a x y z*common a x y +
          triangle a x y z*common a y z + triangle a x y z*common a z x) -
          6*triangle a x y z) := by
      apply congrArg tripleTotal
      funext x y z
      exact point x y z
    _ = _ := by
      rw [triple_sub, triple_add, triple_add, triple_smul, q1, q2, q3, triangle_mass a h]
      ring

theorem variance_mass (a : Ar) (h : MomentLaws a) :
    (∑ x, variance a x) = energy a - 2160 := by
  have edgeMass : pairTotal a = 240 := by norm_num [pairTotal, h.degree, V]
  have first := (first_moment a).trans (triangle_mass a h)
  calc
    _ = pairTotal (fun x y => a x y*(common a x y)^2 - 6*(a x y*common a x y) + 9*a x y) := by
      unfold pairTotal variance
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = energy a - 6*pairTotal (fun x y => a x y*common a x y) + 9*pairTotal a := by
      simp [pairTotal, energy, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [first,edgeMass]; ring

theorem deficit_sum_zero (a : Ar) (h : MomentLaws a) : ∑ x, deficit a x = 0 := by
  have q : (∑ x, deficit a x) = 2*(∑ x,localOrdered a x) - 4320 - 6*(∑ x,variance a x) := by
    unfold deficit
    simp [Finset.sum_sub_distrib, Finset.mul_sum, V] <;> norm_num
  rw [q, ordered_avoided_mass a h, variance_mass a h]
  ring

end OMA.Ramsey24Deficit

namespace OMA.Ramsey24Board

open OMA.Ramsey24Deficit

def indicator (b : Board) : Ar := fun x y => if b x y = true then 1 else 0

private theorem row_size_two (b : Board) (v : Vertex) (s : Finset Vertex)
    (hs : s ∈ rowEdges b v) : s.card = 2 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).2

private theorem pair_in_row (b : Board) (h : Admissible b) (v i j : Vertex) :
    ({i,j} : Finset Vertex) ∈ rowEdges b v ↔
      b v i = true ∧ b v j = true ∧ b i j = true := by
  constructor
  · intro hs
    have hij : i ≠ j := by
      intro eq
      subst j
      have bad := row_size_two b v _ hs
      simp at bad
    obtain ⟨hpair, hsub⟩ := Finset.mem_filter.mp hs
    have ai := hsub (show i ∈ ({i,j} : Finset Vertex) by simp)
    have aj := hsub (show j ∈ ({i,j} : Finset Vertex) by simp)
    exact ⟨(Finset.mem_filter.mp ai).2, (Finset.mem_filter.mp aj).2,
      (Finset.mem_filter.mp hpair).2 i (by simp) j (by simp) hij⟩
  · rintro ⟨hi, hj, he⟩
    have hij : i ≠ j := by
      rintro rfl
      simp [h.diagonal] at he
    have hre : b j i = true := (h.sym j i).trans he
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩, ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | contradiction | assumption
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩

private theorem both_in_pair (s : Finset Vertex) (hc : s.card = 2) (x y : Vertex) :
    (x ∈ s ∧ y ∈ s ∧ x ≠ y) ↔ s = {x,y} := by
  constructor
  · rintro ⟨hx, hy, hxy⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    · rw [hc, Finset.card_pair hxy]
  · rintro rfl
    refine ⟨by simp, by simp, ?_⟩
    rintro rfl
    simp at hc

private theorem oriented_count (s : Finset Vertex) (hc : s.card = 2) :
    (∑ x : Vertex, ∑ y : Vertex, if x ∈ s ∧ y ∈ s ∧ x ≠ y then (1:ℤ) else 0) = 2 := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
  have term (x y : Vertex) :
      (if x ∈ ({i,j} : Finset Vertex) ∧ y ∈ ({i,j} : Finset Vertex) ∧ x ≠ y then (1:ℤ) else 0) =
       (if x=i then (if y=j then (1:ℤ) else 0) else 0) +
       (if x=j then (if y=i then (1:ℤ) else 0) else 0) := by
    by_cases xi : x=i <;> by_cases xj : x=j <;> by_cases yi : y=i <;> by_cases yj : y=j <;> simp_all
  have atom (a d : Vertex) :
      (∑ x : Vertex, ∑ y : Vertex, if x=a then (if y=d then (1:ℤ) else 0) else 0) = 1 := by
    have inner (x : Vertex) :
        (∑ y : Vertex, if x=a then (if y=d then (1:ℤ) else 0) else 0) = if x=a then 1 else 0 := by
      by_cases hx : x=a <;> simp [hx]
    simp_rw [inner]
    simp
  simp_rw [term]
  simp only [Finset.sum_add_distrib, atom] <;> norm_num

theorem ordered_triangle_count (b : Board) (h : Admissible b) (v : Vertex) :
    (∑ x : Vertex, ∑ y : Vertex, triangle (indicator b) v x y) = 30 := by
  let rows := rowEdges b v
  let term (s : Finset Vertex) (x y : Vertex) : ℤ :=
    if x ∈ s ∧ y ∈ s ∧ x ≠ y then 1 else 0
  have expand (x y : Vertex) : triangle (indicator b) v x y = ∑ s ∈ rows, term s x y := by
    have step (s : Finset Vertex) (hs : s ∈ rows) : term s x y = if s = {x,y} then 1 else 0 := by
      simp only [term, both_in_pair s (row_size_two b v s hs)]
    rw [Finset.sum_congr rfl step]
    by_cases e : ({x,y} : Finset Vertex) ∈ rows
    · obtain ⟨ex,ey,exy⟩ := (pair_in_row b h v x y).mp e
      simp [triangle,indicator,ex,ey,exy,e]
    · have no := mt (pair_in_row b h v x y).mpr e
      by_cases ex : b v x = true <;> by_cases ey : b v y = true <;> by_cases exy : b x y = true <;>
        simp_all [triangle,indicator]
  calc
    _ = ∑ x : Vertex, ∑ y : Vertex, ∑ s ∈ rows, term s x y := by simp_rw [expand]
    _ = ∑ x : Vertex, ∑ s ∈ rows, ∑ y : Vertex, term s x y := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ s ∈ rows, ∑ x : Vertex, ∑ y : Vertex, term s x y := Finset.sum_comm
    _ = ∑ _s ∈ rows, (2:ℤ) := by
      apply Finset.sum_congr rfl
      intro s hs
      exact oriented_count s (row_size_two b v s hs)
    _ = 30 := by simp [rows,h.triangles]

private theorem no_four_edges (b : Board) (h : Admissible b) (x y z w : Vertex)
    (hxy : b x y = true) (hxz : b x z = true) (hxw : b x w = true)
    (hyz : b y z = true) (hyw : b y w = true) (hzw : b z w = true) : False := by
  have distinct (i j : Vertex) (e : b i j = true) : i ≠ j := by
    rintro rfl
    simp [h.diagonal] at e
  have xy := distinct _ _ hxy
  have xz := distinct _ _ hxz
  have xw := distinct _ _ hxw
  have yz := distinct _ _ hyz
  have yw := distinct _ _ hyw
  have zw := distinct _ _ hzw
  apply h.noFour {x,y,z,w} (by simp [xy,xz,xw,yz,yw,zw])
  intro i hi j hj hij
  change i ∈ ({x,y,z,w} : Finset Vertex) at hi
  change j ∈ ({x,y,z,w} : Finset Vertex) at hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    first | contradiction | assumption | (rw [h.sym]; assumption)

theorem momentLaws_of_admissible (b : Board) (h : Admissible b) : MomentLaws (indicator b) := by
  constructor
  · intro x y
    unfold indicator
    rw [h.sym x y]
  · intro v
    have heq : (∑ x : Vertex, indicator b v x) = ((adjacentTo b v).card : ℤ) := by
      calc
        _ = ∑ _x ∈ adjacentTo b v, (1:ℤ) := by
          simp [indicator, adjacentTo, Finset.sum_filter]
        _ = _ := by simp
    calc
      _ = ((adjacentTo b v).card : ℤ) := heq
      _ = 10 := by exact_mod_cast h.degree v
  · exact ordered_triangle_count b h
  · intro x y z w
    by_cases xy : b x y = true
    case neg => simp [triangle, indicator, xy]
    by_cases xz : b x z = true
    case neg => simp [triangle, indicator, xz]
    by_cases xw : b x w = true
    case neg => simp [triangle, indicator, xw]
    by_cases yz : b y z = true
    case neg => simp [triangle, indicator, yz]
    by_cases yw : b y w = true
    case neg => simp [triangle, indicator, yw]
    by_cases zw : b z w = true
    case neg => simp [triangle, indicator, zw]
    exact (no_four_edges b h x y z w xy xz xw yz yw zw).elim

theorem all_deficits_zero_of_nonnegative (b : Board) (h : Admissible b)
    (nonneg : ∀ v, 0 ≤ deficit (indicator b) v) : ∀ v, deficit (indicator b) v = 0 := by
  have total := deficit_sum_zero _ (momentLaws_of_admissible b h)
  intro v
  have lower := nonneg v
  have upper : deficit (indicator b) v ≤ ∑ x, deficit (indicator b) x :=
    Finset.single_le_sum (fun x _ => nonneg x) (Finset.mem_univ v)
  omega

theorem target_of_two_exclusions
    (negativeExcluded : ∀ b, Admissible b → ∀ v, 0 ≤ deficit (indicator b) v)
    (equalExcluded : ∀ b, Admissible b → (∀ v, deficit (indicator b) v = 0) → False) :
    RegisteredStatement :=
  target_of_board_exclusion fun b h =>
    equalExcluded b h (all_deficits_zero_of_nonnegative b h (negativeExcluded b h))

end OMA.Ramsey24Board

#print axioms OMA.Ramsey24Board.target_of_two_exclusions
