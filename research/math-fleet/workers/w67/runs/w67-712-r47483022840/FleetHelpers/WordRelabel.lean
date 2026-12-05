import FleetHelpers.DegreeBitmap

namespace FleetHelpers.WordRelabel

open FleetHelpers.CoreDegreeFrontier FleetHelpers.DegreeBitmap

/-- Native word layout has the image of source vertex i in the i-th
hexadecimal digit, starting with the least significant digit. -/
def digit (word i : Nat) : Nat := (word >>> (4*i)) % 16

def permutation (n word : Nat) : List Nat := (List.range n).map (digit word)

/-- Mask bit zero is the first entry in the lexicographic dictionary. -/
def active (dict : List (List Nat)) (mask : Nat) : List (List Nat) :=
  (dict.zipIdx.filter (fun q => mask.testBit q.2)).map Prod.fst

theorem mem_active {dict : List (List Nat)} {mask : Nat} {t : List Nat} :
    t ∈ active dict mask ↔ ∃ i, dict[i]? = some t ∧ mask.testBit i = true := by
  constructor
  · intro h
    obtain ⟨⟨s,i⟩,hm,eq⟩ := List.mem_map.mp h
    obtain ⟨hz,hb⟩ := List.mem_filter.mp hm
    obtain ⟨_,bound,look⟩ := List.mem_zipIdx hz
    have hi : i < dict.length := by simpa using bound
    have hs : s = dict[i] := by simpa using look
    exact ⟨i,by simpa [hi,←hs] using congrArg some eq,hb⟩
  · rintro ⟨i,hi,hb⟩
    apply List.mem_map.mpr
    refine ⟨(t,i),List.mem_filter.mpr ⟨?_,hb⟩,rfl⟩
    exact List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_zipIdx,hi]⟩

def extendRows (n : Nat) (old pairRows : List (List Nat)) : List (List Nat) :=
  old ++ pairRows.map (fun q => q ++ [n])

def signature (edges : List (List Nat)) : Nat := bits (edges.map bits)

def relabeledSignature (word : Nat) (edges : List (List Nat)) : Nat :=
  signature (edges.map (fun e => e.map (digit word)))

def cached (n word : Nat) (source : List (List Nat)) (target : Nat) : Bool :=
  decide ((permutation (n+1) word).Perm (List.range (n+1))) &&
    decide (relabeledSignature word source = target)

def check (n base link target word : Nat) : Bool :=
  cached n word (extendRows n (active (triples n) base) (active (pairs n) link))
    (signature (active (triples (n+1)) target))

/-- A finite edge has precisely the vertices denoted by its inner bitmap. -/
theorem same_vertices {x y : List Nat} (h : bits x = bits y) (i : Nat) :
    i ∈ x ↔ i ∈ y := by
  have hb := congrArg (fun m : Nat => m.testBit i) h
  constructor
  · intro hx
    exact of_decide_eq_true (by rw [←bit_iff,←hb,bit_iff]; exact decide_eq_true hx)
  · intro hy
    exact of_decide_eq_true (by rw [←bit_iff,hb,bit_iff]; exact decide_eq_true hy)

/-- Edge entries can have any order. Repeated vertices and repeated edges are harmless. -/
theorem matched_edge {a b : List (List Nat)} (h : signature a = signature b)
    {edge : List Nat} (he : edge ∈ a) :
    ∃ f ∈ b, ∀ i, i ∈ edge ↔ i ∈ f := by
  have mem : bits edge ∈ b.map bits :=
    (same_vertices h (bits edge)).mp (List.mem_map.mpr ⟨edge,he,rfl⟩)
  obtain ⟨f,hf,hb⟩ := List.mem_map.mp mem
  exact ⟨f,hf,fun i => same_vertices hb.symm i⟩

def Realizes (edges : List (List Nat)) (edge : Nat → Prop) : Prop :=
  ∃ t ∈ edges, ∀ i, edge i ↔ i ∈ t

theorem signature_ext {a b : List (List Nat)} (h : signature a = signature b)
    (edge : Nat → Prop) : Realizes a edge ↔ Realizes b edge := by
  have go : ∀ {x y : List (List Nat)}, signature x = signature y →
      Realizes x edge → Realizes y edge := by
    rintro x y eq ⟨t,ht,he⟩
    obtain ⟨f,hf,same⟩ := matched_edge eq ht
    exact ⟨f,hf,fun i => (he i).trans (same i)⟩
  exact ⟨go h,go h.symm⟩

/-- The certified vertex permutation carries this entire extended edge family onto
the target family. Equality is extensional in vertices, edges and their labels. -/
theorem reflects (n base link target word : Nat) (yes : check n base link target word = true) :
    (permutation (n+1) word).Perm (List.range (n+1)) ∧
    ∀ edge : Nat → Prop,
      (∃ t ∈ extendRows n (active (triples n) base) (active (pairs n) link),
        ∀ v, edge v ↔ ∃ u ∈ t, digit word u = v) ↔
      Realizes (active (triples (n+1)) target) edge := by
  obtain ⟨hp, hs⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨of_decide_eq_true hp,?_⟩
  intro edge
  have iff := signature_ext (of_decide_eq_true hs) edge
  apply Iff.trans _ iff
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨t.map (digit word),List.mem_map.mpr ⟨t,ht,rfl⟩,
      fun v => (h v).trans List.mem_map.symm⟩
  · rintro ⟨f,hf,h⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    exact ⟨t,ht,fun v => (h v).trans List.mem_map⟩

end FleetHelpers.WordRelabel
