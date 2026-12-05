import ApexEndpointNeighbors
import RamseyWitness
import TruncatedOrders

/-! Index every surviving point at order p²+p−2 and transfer its p distinct red
neighbors to the usual finite vertex set. -/
namespace Ramsey552.ApexEndpointOrder
open EdgePentagons PrimeFiber RegularOrders ApexEndpointNeighbors

abbrev Survivor (p : Nat) := {x : Full p // Keep x}
abbrev Slots (p : Nat) := Sum (Fin (p*p-1)) (Fin (p-1))

private def down {n : Nat} (x : Fin n) (ne : x.val≠0) : Fin (n-1) :=
  ⟨x.val-1,by have := x.isLt;omega⟩

private def up {n : Nat} (pos : 0<n) (x : Fin (n-1)) : Fin n :=
  ⟨x.val+1,by have := x.isLt;omega⟩

private theorem up_down {n : Nat} (pos : 0<n) (x : Fin n) (ne : x.val≠0) :
    up pos (down x ne)=x := Fin.ext (by dsimp [up,down];omega)

private theorem down_up {n : Nat} (pos : 0<n) (x : Fin (n-1)) :
    down (up pos x) (by simp [up])=x := Fin.ext (by simp [up,down])

private theorem live_code {p : Nat} (pos : 0<p) (u : Vertex p p) :
    Keep (.inl u) ↔ (encode u).val≠0 := by
  change (u.1.val≠0 ∨ u.2.val≠0) ↔ u.2.val+u.1.val*p≠0
  constructor
  · rintro (h|h)
    · have := Nat.mul_pos (show 0<u.1.val by omega) pos
      omega
    · omega
  · intro ne
    by_cases h : u.1.val=0
    · right
      intro h2
      simp [h,h2] at ne
    · exact Or.inl h

private def pack {p : Nat} (pos : 0<p) : Survivor p → Slots p
  | ⟨.inl u,h⟩ => .inl (down (encode u) ((live_code pos u).mp h))
  | ⟨.inr j,h⟩ => .inr (down j h)

private def unpack {p : Nat} (pos : 0<p) : Slots p → Survivor p
  | .inl i =>
    let z := up (Nat.mul_pos pos pos) i
    ⟨.inl (decode pos z),(live_code pos _).mpr (by rw [encode_decode];simp [z,up])⟩
  | .inr j => ⟨.inr (up pos j),by change j.val+1≠0;omega⟩

private theorem unpack_pack {p : Nat} (pos : 0<p) (x : Survivor p) :
    unpack pos (pack pos x)=x := by
  rcases x with ⟨u,alive⟩
  apply Subtype.ext
  cases u <;> simp [pack,unpack,up_down,decode_encode] <;> exact up_down _ _ _

private theorem pack_unpack {p : Nat} (pos : 0<p) (x : Slots p) :
    pack pos (unpack pos x)=x := by
  cases x <;> simp [pack,unpack,encode_decode,down_up]

def Minimum {V : Type} (g : Graph V) (d : Nat) : Prop :=
  ∀x,∃ f : Fin d → V, (∀i j,f i=f j → i=j) ∧ ∀i,g.adj x (f i)

private theorem relabel {V W : Type} {d : Nat} (g : Graph V) (reg : Minimum g d)
    (f : V→W) (b : W→V) (bf : ∀x,b (f x)=x) (fb : ∀x,f (b x)=x) :
    Minimum (transport g b (fun x y e => by rw [←fb x,←fb y,e])) d := by
  intro x
  obtain ⟨h,inj,neighbors⟩ := reg (b x)
  refine ⟨fun i=>f (h i),fun i j e=>inj _ _ (by simpa only [bf] using congrArg b e),?_⟩
  intro i
  change g.adj (b x) (b (f (h i)))
  rw [bf]
  exact neighbors i

theorem at_order {p : Nat} (big : 2<p) (prime : PrimeRuler.PrimeDivisor p) :
    ∃ g : Graph (Fin (p*p-2+p)), Minimum g p := by
  have pos : 0<p := by omega
  let ambient := ApexAmbient.graph (t:=p) (p:=p) id (fun i j e=>e) (Nat.le_refl _) prime
  let kept := transport ambient (fun x : Survivor p => x.val) (fun x y e=>Subtype.ext e)
  have reg : Minimum kept p := by
    intro x
    obtain ⟨h,inj,neighbors⟩ := ApexEndpointNeighbors.minimum big prime x.val x.property
    exact ⟨fun i=>⟨h i,(neighbors i).1⟩,
      fun i j e=>inj i j (congrArg Subtype.val e),fun i=>(neighbors i).2⟩
  let f (x : Survivor p) := glue (pack pos x)
  let b (y : Fin ((p*p-1)+(p-1))) := unpack pos (split y)
  have bf (x) : b (f x)=x := by simp [b,f,split_glue,unpack_pack]
  have fb (x) : f (b x)=x := by simp [b,f,pack_unpack,glue_split]
  have sol := relabel kept reg f b bf fb
  have p2 := Nat.mul_pos pos pos
  have large := Nat.mul_le_mul_left p (show 2≤p by omega)
  have eq : (p*p-1)+(p-1)=p*p-2+p := by omega
  rw [←eq]
  exact ⟨_,sol⟩

/-- p distinct red neighbors rule out m distinct blue neighbors on m+p vertices. -/
theorem excludes_blue_star {m d : Nat} (g : Graph (Fin (m+d))) (minimum : Minimum g d) :
    ¬RamseyWitness.BlueStar g m := by
  rintro ⟨x,h,hi,blue⟩
  obtain ⟨f,fi,red⟩ := minimum x
  let a := (List.finRange d).map f
  let b := (List.finRange m).map h
  have an : a.Nodup := List.Pairwise.map f (fun i j neq e => neq (fi i j e)) (List.nodup_finRange d)
  have bn : b.Nodup := List.Pairwise.map h (fun i j neq e => neq (hi i j e)) (List.nodup_finRange m)
  have re {v} (hv : v∈a) : g.adj x v := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact red i
  have bl {v} (hv : v∈b) : x≠v ∧ ¬g.adj x v := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact blue i
  have unique : (x::(a++b)).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro hx
      rcases List.mem_append.mp hx with aa|bb
      · exact g.loopless x (re aa)
      · exact (bl bb).1 rfl
    · exact List.nodup_append.mpr ⟨an,bn,fun v hv w hw e=>(bl hw).2 (e ▸ re hv)⟩
  have bound := unique.length_le_of_subset (l₂:=List.finRange (m+d)) (fun v _=>List.mem_finRange v)
  simp [a,b] at bound
  omega

theorem witness {p : Nat} (odd : p%2=1) (prime : TruncatedOrders.Prime p) :
    ∃ g : Graph (Fin (p*p-2+p)), ¬RamseyWitness.BlueStar g (p*p-2) := by
  have hp := prime.1
  obtain ⟨g,reg⟩ := at_order (p:=p) (by omega) (PrimeCheck.divisor (by omega) prime.2)
  exact ⟨g,excludes_blue_star g reg⟩

#print axioms at_order
#print axioms excludes_blue_star
#print axioms witness
end Ramsey552.ApexEndpointOrder
