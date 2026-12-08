import DiameterGraphStructure

namespace Erdos132.DiameterGraph

variable {V : Type*}

/-- Every pair of edges has a cross incidence. For disjoint edges this excludes induced 2K₂. -/
def OneCross (G : SimpleGraph V) : Prop :=
  ∀ {a b c d : V}, G.Adj a b → G.Adj c d →
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

def WithoutTriangle (G : SimpleGraph V) : Prop :=
  ∀ {a b c : V}, G.Adj a b → G.Adj b c → G.Adj c a → False

structure InducedFour (G : SimpleGraph V) (p u v q : V) : Prop where
  pu : G.Adj p u
  uv : G.Adj u v
  vq : G.Adj v q
  pv : ¬G.Adj p v
  uq : ¬G.Adj u q
  pq : ¬G.Adj p q
  ends : p ≠ q
  leftSkip : p ≠ v
  rightSkip : u ≠ q

structure OutsideFour (x p u v q : V) : Prop where
  neP : x ≠ p
  neU : x ≠ u
  neV : x ≠ v
  neQ : x ≠ q

private theorem cross_of_adjacent_ends {G : SimpleGraph V} (common : UniqueCommon G)
    {x y r s : V} (xy : G.Adj x y) (rs : G.Adj r s) (yr : y≠r) (xs : x≠s) :
    ¬(G.Adj x r ∧ G.Adj y s) :=
  fun h => xs (common yr.symm h.1.symm xy.symm rs h.2)

private theorem same_triangle_neighbors {G : SimpleGraph V} (common : UniqueCommon G)
    {x a b c : V} (xc : x≠c) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) :
    ¬(G.Adj x a ∧ G.Adj x b) :=
  fun h => xc (common ab.ne h.1.symm h.2.symm ac bc)

/-- With a triangle present every outside edge would force a triangle edge to lack a cross. -/
theorem one_cross_triangle_leaves {G : SimpleGraph V} (common : UniqueCommon G) (cross : OneCross G)
    {a b c x y : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a)
    (hx : Outside x a b c) (hy : Outside y a b c) : ¬G.Adj x y := by
  intro xy
  have c1 := cross xy ab
  have c2 := cross xy bc
  have c3 := cross xy ca
  have x1 := same_triangle_neighbors common hx.2.2 ab ca.symm bc
  have x2 := same_triangle_neighbors common hx.1 bc ab.symm ca
  have x3 := same_triangle_neighbors common hx.2.1 ca bc.symm ab
  have y1 := same_triangle_neighbors common hy.2.2 ab ca.symm bc
  have y2 := same_triangle_neighbors common hy.1 bc ab.symm ca
  have y3 := same_triangle_neighbors common hy.2.1 ca bc.symm ab
  have t1 := cross_of_adjacent_ends common xy ab hy.1 hx.2.1
  have t2 := cross_of_adjacent_ends common xy ab.symm hy.2.1 hx.1
  have t3 := cross_of_adjacent_ends common xy bc hy.2.1 hx.2.2
  have t4 := cross_of_adjacent_ends common xy bc.symm hy.2.2 hx.2.1
  have t5 := cross_of_adjacent_ends common xy ca hy.2.2 hx.1
  have t6 := cross_of_adjacent_ends common xy ca.symm hy.1 hx.2.2
  tauto

/-- For an outside site its four adjacent path positions are empty, {u}, {v}, or {p,q}. -/
def PathNeighbors (G : SimpleGraph V) (x p u v q : V) : Prop :=
  (¬G.Adj x p ∧ ¬G.Adj x u ∧ ¬G.Adj x v ∧ ¬G.Adj x q) ∨
  (¬G.Adj x p ∧ G.Adj x u ∧ ¬G.Adj x v ∧ ¬G.Adj x q) ∨
  (¬G.Adj x p ∧ ¬G.Adj x u ∧ G.Adj x v ∧ ¬G.Adj x q) ∨
  (G.Adj x p ∧ ¬G.Adj x u ∧ ¬G.Adj x v ∧ G.Adj x q)

theorem path_neighbor_types {G : SimpleGraph V} (common : UniqueCommon G) (cross : OneCross G)
    (tri : WithoutTriangle G) {x p u v q : V} (P : InducedFour G p u v q)
    (hx : OutsideFour x p u v q) : PathNeighbors G x p u v q := by
  have notPU : ¬(G.Adj x p ∧ G.Adj x u) := fun h => tri h.1 P.pu h.2.symm
  have notUV : ¬(G.Adj x u ∧ G.Adj x v) := fun h => tri h.1 P.uv h.2.symm
  have notVQ : ¬(G.Adj x v ∧ G.Adj x q) := fun h => tri h.1 P.vq h.2.symm
  have notPV : ¬(G.Adj x p ∧ G.Adj x v) :=
    fun h => hx.neU (common P.leftSkip h.1.symm h.2.symm P.pu P.uv.symm)
  have notUQ : ¬(G.Adj x u ∧ G.Adj x q) :=
    fun h => hx.neV (common P.rightSkip h.1.symm h.2.symm P.uv P.vq.symm)
  have moreP (xp : G.Adj x p) : G.Adj x q := by
    rcases cross xp P.vq with xv | xq | pv | pq
    · exact False.elim (notPV ⟨xp,xv⟩)
    · exact xq
    · exact False.elim (P.pv pv)
    · exact False.elim (P.pq pq)
  have moreQ (xq : G.Adj x q) : G.Adj x p := by
    rcases cross xq P.pu with xp | xu | qp | qu
    · exact xp
    · exact False.elim (notUQ ⟨xu,xq⟩)
    · exact False.elim (P.pq qp.symm)
    · exact False.elim (P.uq qu.symm)
  unfold PathNeighbors
  classical
  by_cases e1 : G.Adj x p <;> by_cases e2 : G.Adj x u <;>
    by_cases e3 : G.Adj x v <;> by_cases e4 : G.Adj x q <;> tauto

/-- Every pair of outside sites is a nonedge, even if either has no path neighbors. -/
theorem path_outside_independent {G : SimpleGraph V} (common : UniqueCommon G) (cross : OneCross G)
    (tri : WithoutTriangle G) {x y p u v q : V} (P : InducedFour G p u v q)
    (hx : OutsideFour x p u v q) (hy : OutsideFour y p u v q) : ¬G.Adj x y := by
  intro xy
  have X := path_neighbor_types common cross tri P hx
  have Y := path_neighbor_types common cross tri P hy
  unfold PathNeighbors at X Y
  have c1 := cross xy P.pu
  have c2 := cross xy P.uv
  have c3 := cross xy P.vq
  have self (z : V) : ¬(G.Adj x z ∧ G.Adj y z) :=
    fun h => tri xy h.2 h.1.symm
  have sp := self p
  have su := self u
  have sv := self v
  have sq := self q
  have t1 := cross_of_adjacent_ends common xy P.pu hy.neP hx.neU
  have t2 := cross_of_adjacent_ends common xy P.pu.symm hy.neU hx.neP
  have t3 := cross_of_adjacent_ends common xy P.uv hy.neU hx.neV
  have t4 := cross_of_adjacent_ends common xy P.uv.symm hy.neV hx.neU
  have t5 := cross_of_adjacent_ends common xy P.vq hy.neV hx.neQ
  have t6 := cross_of_adjacent_ends common xy P.vq.symm hy.neQ hx.neV
  rcases X with X|X|X|X <;> rcases Y with Y|Y|Y|Y <;> tauto

/-- A path-closing fifth vertex forces every other outside vertex to be isolated. -/
theorem fifth_forces_isolates {G : SimpleGraph V} (common : UniqueCommon G) (cross : OneCross G)
    (tri : WithoutTriangle G) {z x p u v q : V} (P : InducedFour G p u v q)
    (hz : OutsideFour z p u v q) (hx : OutsideFour x p u v q) (xz : x≠z)
    (zp : G.Adj z p) (zq : G.Adj z q) : ∀ y, ¬G.Adj x y := by
  have X := path_neighbor_types common cross tri P hx
  unfold PathNeighbors at X
  have noXZ := path_outside_independent common cross tri P hx hz
  have zu : ¬G.Adj u z := fun e => tri zp P.pu e
  have zv : ¬G.Adj v z := fun e => tri zq P.vq.symm e
  have noU (xu : G.Adj x u) : False := by
    have cc := cross xu zq
    have missQ := P.uq
    tauto
  have noV (xv : G.Adj x v) : False := by
    have cc := cross xv zp
    have missP : ¬G.Adj v p := fun e => P.pv e.symm
    tauto
  have noBoth : ¬(G.Adj x p ∧ G.Adj x q) :=
    fun h => xz (common P.ends h.1.symm h.2.symm zp.symm zq.symm)
  have ends : ¬G.Adj x p ∧ ¬G.Adj x q := by tauto
  intro y xy
  by_cases hp : y=p
  · exact ends.1 (hp ▸ xy)
  by_cases hu : y=u
  · exact noU (hu ▸ xy)
  by_cases hv : y=v
  · exact noV (hv ▸ xy)
  by_cases hq : y=q
  · exact ends.2 (hq ▸ xy)
  exact path_outside_independent common cross tri P hx ⟨hp,hu,hv,hq⟩ xy


/-- All edges of a double star meet one of the two adjacent centers. -/
def DoubleStar (G : SimpleGraph V) : Prop :=
  ∃ u v, G.Adj u v ∧ ∀ x y, G.Adj x y → x=u ∨ x=v ∨ y=u ∨ y=v

/-- Five specified sites induce a pentagon and all other sites are isolated.
The fourth and fifth sides are recorded separately from the induced path. -/
def FiveCycle (G : SimpleGraph V) : Prop :=
  ∃ p u v q z, InducedFour G p u v q ∧ OutsideFour z p u v q ∧
    G.Adj z p ∧ G.Adj z q ∧ ¬G.Adj z u ∧ ¬G.Adj z v ∧
    ∀ x, OutsideFour x p u v q → x≠z → ∀ y, ¬G.Adj x y

/-- Every edge meets the triangle, and an outside vertex attaches to at most one hub. -/
def TriangleLeaves (G : SimpleGraph V) : Prop :=
  ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
    (∀ x y, Outside x a b c → Outside y a b c → ¬G.Adj x y) ∧
    (∀ x, Outside x a b c → ¬(G.Adj x a ∧ G.Adj x b) ∧
      ¬(G.Adj x b ∧ G.Adj x c) ∧ ¬(G.Adj x c ∧ G.Adj x a))

theorem path_alternatives {G : SimpleGraph V} (common : UniqueCommon G) (cross : OneCross G)
    (tri : WithoutTriangle G) {p u v q : V} (P : InducedFour G p u v q) :
    DoubleStar G ∨ FiveCycle G := by
  classical
  by_cases fifth : ∃ z, OutsideFour z p u v q ∧ G.Adj z p ∧ G.Adj z q
  · obtain ⟨z,hz,zp,zq⟩ := fifth
    exact Or.inr ⟨p,u,v,q,z,P,hz,zp,zq,(fun zu => tri zp P.pu zu.symm),
      (fun zv => tri zq P.vq.symm zv.symm),
      fun x hx xz => fifth_forces_isolates common cross tri P hz hx xz zp zq⟩
  left
  refine ⟨u,v,P.uv,?_⟩
  have miss {x : V} (hx : OutsideFour x p u v q) : ¬G.Adj x p ∧ ¬G.Adj x q := by
    have X := path_neighbor_types common cross tri P hx
    have neither : ¬(G.Adj x p ∧ G.Adj x q) := fun pair => fifth ⟨x,hx,pair⟩
    unfold PathNeighbors at X
    tauto
  intro x y xy
  by_contra! h
  obtain ⟨xu,xv,yu,yv⟩ := h
  have ifP {w : V} (edge : G.Adj w p) (wu : w≠u) (wv : w≠v) : False := by
    have wp : w≠p := edge.ne
    have wq : w≠q := fun eq => P.pq (eq ▸ edge.symm)
    exact (miss ⟨wp,wu,wv,wq⟩).1 edge
  have ifQ {w : V} (edge : G.Adj w q) (wu : w≠u) (wv : w≠v) : False := by
    have wp : w≠p := fun eq => P.pq (eq ▸ edge)
    have wq : w≠q := edge.ne
    exact (miss ⟨wp,wu,wv,wq⟩).2 edge
  have xp : x≠p := fun eq => ifP (eq ▸ xy.symm) yu yv
  have xq : x≠q := fun eq => ifQ (eq ▸ xy.symm) yu yv
  have yp : y≠p := fun eq => ifP (eq ▸ xy) xu xv
  have yq : y≠q := fun eq => ifQ (eq ▸ xy) xu xv
  exact path_outside_independent common cross tri P ⟨xp,xu,xv,xq⟩ ⟨yp,yu,yv,yq⟩ xy

private theorem assemble_path {G : SimpleGraph V} (common : UniqueCommon G) (tri : WithoutTriangle G)
    {p u v q : V} (pu : G.Adj p u) (uv : G.Adj u v) (vq : G.Adj v q)
    (pv : p≠v) (uq : u≠q) (pq : p≠q) : ∃ a b c d, InducedFour G a b c d :=
  ⟨p,u,v,q,pu,uv,vq,(fun edge => tri pu uv edge.symm),(fun edge => tri uv vq edge.symm),
    (fun edge => uq (common pv pu uv.symm edge vq)),pq,pv,uq⟩

/-- The complete classification, allowing an empty carrier and arbitrarily many isolates. -/
theorem one_cross_classification (G : SimpleGraph V) (common : UniqueCommon G) (cross : OneCross G) :
    (∀ u v, ¬G.Adj u v) ∨ (∃ a, ∀ u v, G.Adj u v → u=a ∨ v=a) ∨
      DoubleStar G ∨ FiveCycle G ∨ TriangleLeaves G := by
  classical
  by_cases triangle : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · obtain ⟨a,b,c,ab,bc,ca⟩ := triangle
    right; right; right; right
    exact ⟨a,b,c,ab,bc,ca,(fun x y hx hy => one_cross_triangle_leaves common cross ab bc ca hx hy),
      fun x hx => ⟨same_triangle_neighbors common hx.2.2 ab ca.symm bc,
        same_triangle_neighbors common hx.1 bc ab.symm ca,
        same_triangle_neighbors common hx.2.1 ca bc.symm ab⟩⟩
  have tri : WithoutTriangle G := fun {a b c} ab bc ca => triangle ⟨a,b,c,ab,bc,ca⟩
  by_cases path : ∃ p u v q, InducedFour G p u v q
  · obtain ⟨p,u,v,q,P⟩ := path
    rcases path_alternatives common cross tri P with h|h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have vacuous : CrossCondition G := by
    intro a b c d ab cd ac ad bc bd
    exfalso
    apply path
    rcases cross ab cd with edge|edge|edge|edge
    · exact assemble_path common tri ab.symm edge cd bc ad bd
    · exact assemble_path common tri ab.symm edge cd.symm bd ac bc
    · exact assemble_path common tri ab edge cd ac bd ad
    · exact assemble_path common tri ab edge cd.symm ad bc ac
  rcases star_or_triangle_star G common vacuous with empty|star|tristar
  · exact Or.inl empty
  · exact Or.inr (Or.inl star)
  · obtain ⟨a,b,c,ab,bc,ca,_⟩ := tristar
    exact False.elim (tri ab bc ca)

end Erdos132.DiameterGraph

#print axioms Erdos132.DiameterGraph.one_cross_triangle_leaves
#print axioms Erdos132.DiameterGraph.path_neighbor_types
#print axioms Erdos132.DiameterGraph.path_outside_independent
#print axioms Erdos132.DiameterGraph.fifth_forces_isolates
#print axioms Erdos132.DiameterGraph.path_alternatives
#print axioms Erdos132.DiameterGraph.one_cross_classification
