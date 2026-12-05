module
public import Init
public section
namespace Erdos132.Coverage.TriangleJoin

abbrev Profile := Fin 4096

structure Edge where
  dst : Profile
  shade : Fin 4
  deriving DecidableEq

structure Triple where
  x : Profile
  y : Profile
  z : Profile
  xy : Fin 4
  xz : Fin 4
  yz : Fin 4
  deriving DecidableEq

/-- Each pair entry records its two six-site profiles and their mutual edge. -/
abbrev Adjacency := Profile → List Edge

@[expose] def compatible (a : Adjacency) (t : Triple) : Prop :=
  ⟨t.y,t.xy⟩ ∈ a t.x ∧ ⟨t.z,t.xz⟩ ∈ a t.x ∧ ⟨t.z,t.yz⟩ ∈ a t.y

@[expose] def close (x : Profile) (xy xz yz : Edge) : Option Triple :=
  if yz.dst = xz.dst then some ⟨x,xy.dst,xz.dst,xy.shade,xz.shade,yz.shade⟩ else none

/-- The list join allows equal profiles, and preserves every choice of each
mutual colour. Distinct sites may have equal six-site colour profiles. -/
@[expose] def triangles (profiles : List Profile) (a : Adjacency) : List Triple :=
  profiles.flatMap fun x => (a x).flatMap fun xy => (a x).flatMap fun xz =>
    (a xy.dst).filterMap (close x xy xz)

/-- No geometrically possible choice can disappear in the compatibility join. -/
theorem mem_triangles {profiles : List Profile} {a : Adjacency} (t : Triple)
    (root : t.x ∈ profiles) (h : compatible a t) : t ∈ triangles profiles a := by
  obtain ⟨xy,xz,yz⟩ := h
  apply List.mem_flatMap.mpr
  refine ⟨t.x,root,List.mem_flatMap.mpr ?_⟩
  refine ⟨⟨t.y,t.xy⟩,xy,List.mem_flatMap.mpr ?_⟩
  refine ⟨⟨t.z,t.xz⟩,xz,List.mem_filterMap.mpr ?_⟩
  refine ⟨⟨t.z,t.yz⟩,yz,?_⟩
  cases t
  simp [close]

/-- A checked result for every listed triangle covers every triple whose
three induced pairs occur in the compatibility table. -/
theorem all_of_checked (profiles : List Profile) (a : Adjacency) (ok : Triple → Bool)
    (hv : (triangles profiles a).all ok = true) (t : Triple)
    (root : t.x ∈ profiles) (h : compatible a t) : ok t = true :=
  (List.all_eq_true.mp hv) t (mem_triangles t root h)

end Erdos132.Coverage.TriangleJoin

#print axioms Erdos132.Coverage.TriangleJoin.mem_triangles
#print axioms Erdos132.Coverage.TriangleJoin.all_of_checked
