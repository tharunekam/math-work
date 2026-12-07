module
prelude
public import W868Draft.SixStructure
public import Init.Omega
public import W868Draft.SixWheelExtension

@[expose] public section
namespace W868.SixCover

open W868.SixStructure
universe u

private theorem edge_comm : ∀ i j : V, edge i j = edge j i := by decide
private theorem reverse_lt : ∀ i j : V, i ≠ j → ¬ i < j → j < i := by decide
private theorem six_distinct : ∀ i j k l : V, i < j → j < k → k < l →
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by decide
private theorem cast_inj : ∀ i j : Fin 3, i.castSucc = j.castSucc → i = j := by decide
private theorem cast_ne_three : ∀ i : Fin 3, i.castSucc ≠ (3 : Fin 4) := by decide

private def pairs : List (V × V) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

private theorem pairs_ok : ∀ i j : V, i < j → pairs[edge i j]? = some (i,j) := by decide

private def wheelPairs : List (V × V) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5),(5,1)]

private theorem wheel_ok : ∀ i j : V, SixWheel.adjacent i j = true →
    i ≠ j ∧ ((i,j) ∈ wheelPairs ∨ (j,i) ∈ wheelPairs) := by decide

/-- Any K₄-free graph on a six-vertex core admits a four-colouring that can
be extended simultaneously to any independent family of further vertices. -/
theorem precolour {X : Type u} (R : V → V → Prop) (N : X → V → Prop)
    (symm : ∀ i j, R i j → R j i) (irr : ∀ i, ¬ R i i)
    (free : ∀ i j k l, R i j → R i k → R i l → R j k → R j l → R k l → False)
    (external : ∀ x i j k, N x i → N x j → N x k → R i j → R i k → R j k → False) :
    ∃ f : V → Fin 4, (∀ i j, R i j → f i ≠ f j) ∧ ∀ x : X, ∃ c : Fin 4, ∀ i, N x i → f i ≠ c := by
  classical
  let a (k : Nat) := match pairs[k]? with
    | some (i,j) => decide (R i j)
    | none => false
  have ordered (i j : V) (lt : i<j) : R i j ↔ a (edge i j)=true := by
    simp [a,pairs_ok i j lt]
  have reflect (i j : V) (ne : i≠j) : R i j ↔ a (edge i j)=true := by
    rcases Classical.em (i<j) with lt | lt
    · exact ordered i j lt
    · have gt : j<i := reverse_lt i j ne lt
      rw [edge_comm i j]
      exact Iff.trans ⟨symm i j,symm j i⟩ (ordered j i gt)
  rcases classify a with four | three | wheel
  · obtain ⟨i,j,k,l,ij,jk,kl,h⟩ := four
    have bit (x y : V) (ne : x≠y) (he : edge x y ∈ quadEdges i j k l) : R x y :=
      (reflect x y ne).mpr (h _ he)
    exfalso
    obtain ⟨nij,nik,nil,njk,njl,nkl⟩ := six_distinct i j k l ij jk kl
    exact free i j k l (bit i j nij (by simp [quadEdges])) (bit i k nik (by simp [quadEdges]))
      (bit i l nil (by simp [quadEdges])) (bit j k njk (by simp [quadEdges]))
      (bit j l njl (by simp [quadEdges])) (bit k l nkl (by simp [quadEdges]))
  · obtain ⟨c,proper⟩ := three
    refine ⟨fun i => (c i).castSucc, ?_, ?_⟩
    · intro i j adj eq
      have ne : i ≠ j := by rintro rfl; exact irr _ adj
      have same : c i=c j := cast_inj _ _ eq
      rcases Classical.em (i<j) with lt | lt
      · exact proper i j lt ((ordered i j lt).mp adj) same
      · have gt : j<i := reverse_lt i j ne lt
        exact proper j i gt ((ordered j i gt).mp (symm i j adj)) same.symm
    · intro x
      exact ⟨3,fun i _ eq => cast_ne_three (c i) eq⟩
  · obtain ⟨p,g,left,right,h⟩ := wheel
    apply SixWheel.precolour R N irr free external p g right
    intro i j ij
    obtain ⟨ne,mem⟩ := wheel_ok i j ij
    have pne : p i ≠ p j := by
      intro eq
      exact ne ((left i).symm.trans ((congrArg g eq).trans (left j)))
    apply (reflect _ _ pne).mpr
    apply h
    change edge (p i) (p j) ∈ wheelPairs.map (fun z => edge (p z.1) (p z.2))
    rcases mem with m | m
    · exact List.mem_map.mpr ⟨(i,j),m,rfl⟩
    · exact List.mem_map.mpr ⟨(j,i),m,edge_comm _ _⟩

/-- A simple graph with a vertex cover whose vertices have distinct indices
in `Fin 6` is four-colourable, even when the graph itself is infinite. -/
theorem colour_of_indexed_cover {X : Type u} (R : X → X → Prop) (index : X → Option V)
    (symm : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (free : ∀ x y z w, R x y → R x z → R x w → R y z → R y w → R z w → False)
    (unique : ∀ {x y i}, index x=some i → index y=some i → x=y)
    (cover : ∀ x y, index x=none → index y=none → ¬ R x y) :
    ∃ c : X → Fin 4, ∀ x y, R x y → c x ≠ c y := by
  classical
  let A (i j : V) := ∃ u v, index u=some i ∧ index v=some j ∧ R u v
  let N (x : X) (i : V) := ∃ u, index u=some i ∧ R x u
  have lift {i j : V} {x y : X} (hx : index x=some i) (hy : index y=some j) : A i j ↔ R x y := by
    constructor
    · rintro ⟨u,v,hu,hv,h⟩
      simpa only [unique hu hx,unique hv hy] using h
    · exact fun h => ⟨x,y,hx,hy,h⟩
  have asymm (i j : V) : A i j → A j i := by
    rintro ⟨u,v,hu,hv,h⟩; exact ⟨v,u,hv,hu,symm u v h⟩
  have airr (i : V) : ¬ A i i := by
    rintro ⟨u,v,hu,hv,h⟩
    exact irr u (by simpa only [unique hv hu] using h)
  have afree (i j k l : V) : A i j → A i k → A i l → A j k → A j l → A k l → False := by
    intro ij ik il jk jl kl
    obtain ⟨x,y,hx,hy,xy⟩ := ij
    obtain ⟨x',z,hx',hz,xz⟩ := ik
    obtain ⟨x'',w,hx'',hw,xw⟩ := il
    apply free x y z w xy (by simpa only [unique hx' hx] using xz) (by simpa only [unique hx'' hx] using xw)
    · exact (lift hy hz).mp jk
    · exact (lift hy hw).mp jl
    · exact (lift hz hw).mp kl
  have outside (x : X) (i j k : V) : N x i → N x j → N x k → A i j → A i k → A j k → False := by
    rintro ⟨u,hu,xu⟩ ⟨v,hv,xv⟩ ⟨w,hw,xw⟩ ij ik jk
    exact free x u v w xu xv xw ((lift hu hv).mp ij) ((lift hu hw).mp ik) ((lift hv hw).mp jk)
  obtain ⟨f,valid,missing⟩ := precolour A N asymm airr afree outside
  let c (x : X) := match index x with
    | some i => f i
    | none => Classical.choose (missing x)
  refine ⟨c, ?_⟩
  intro x y xy
  cases hx : index x with
  | none =>
    cases hy : index y with
    | none => exact False.elim (cover x y hx hy xy)
    | some j =>
      have neq := (Classical.choose_spec (missing x)) j ⟨y,hy,xy⟩
      simpa only [c,hx,hy] using neq.symm
  | some i =>
    cases hy : index y with
    | none =>
      have neq := (Classical.choose_spec (missing y)) i ⟨x,hx,symm x y xy⟩
      simpa only [c,hx,hy] using neq
    | some j => simpa only [c,hx,hy] using valid i j ((lift hx hy).mpr xy)

end W868.SixCover

#print axioms W868.SixCover.precolour
#print axioms W868.SixCover.colour_of_indexed_cover
