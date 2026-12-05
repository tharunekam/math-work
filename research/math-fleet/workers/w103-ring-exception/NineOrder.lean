import NineRingLift

/-! Label the exceptional graph's 81 vertices by their four ternary digits. -/
namespace Ramsey552.NineOrder
open NineRingLift

def index (x : Vertex) : Fin 81 :=
  ⟨27*x.1.1.val+9*x.1.2.val+3*x.2.1.val+x.2.2.val,by
    have:=x.1.1.isLt;have:=x.1.2.isLt;have:=x.2.1.isLt;have:=x.2.2.isLt;omega⟩

def digit (z n : Nat) : Fin 3 := ⟨z/n%3,Nat.mod_lt _ (by decide)⟩

def decode (z : Fin 81) : Vertex :=
  ((digit z.val 27,digit z.val 9),(digit z.val 3,digit z.val 1))

theorem decode_index (x : Vertex) : decode (index x)=x := by
  have a:=x.1.1.isLt;have b:=x.1.2.isLt;have c:=x.2.1.isLt;have d:=x.2.2.isLt
  apply Prod.ext <;> apply Prod.ext <;> apply Fin.ext <;> dsimp only [decode,digit,index] <;> omega

theorem index_decode (z : Fin 81) : index (decode z)=z := by
  have h:=z.isLt
  apply Fin.ext
  dsimp only [decode,digit,index]
  omega

/-- The exceptional graph is a simple 6-regular C4-free graph on Fin 81. -/
theorem attained : BoundaryInfinite.RegularC4Free 6 81 := by
  have D {x y : Fin 81} (e : decode x=decode y) : x=y := (index_decode x).symm.trans ((congrArg index e).trans (index_decode y))
  have I {x y : Vertex} (e : index x=index y) : x=y := (decode_index x).symm.trans ((congrArg decode e).trans (decode_index y))
  refine ⟨fun x y=>Adj (decode x) (decode y),fun _ _ h=>symmetric h,fun x=>loopless _,
    fun _ _ _ _ xy xz yz xw yw=>D (common_unique (fun e=>xy (D e)) xz yz xw yw),?_⟩
  intro x
  obtain ⟨f,inj,image⟩:=degree (decode x)
  refine ⟨fun i=>index (f i),fun a b h=>inj a b (I h),?_⟩
  intro y
  change Adj (decode x) (decode y) ↔ ∃ i,index (f i)=y
  rw [image]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,(congrArg index h).trans (index_decode y)⟩
  · rintro ⟨i,h⟩
    exact ⟨i,(decode_index _).symm.trans (congrArg decode h)⟩

#print axioms decode_index
#print axioms index_decode
#print axioms attained
end Ramsey552.NineOrder
