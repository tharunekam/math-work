module
public import Init
public section

namespace Erdos132.FiveCircularDeck

def chord (larger smaller : Nat) : Nat :=
  min (larger-smaller) (12-(larger-smaller))

def ringEdges (a b c d : Nat) : List Nat :=
  [chord b a,chord c a,chord d a,chord c b,chord d b,chord d c]

def rareCount (a b c d : Nat) : Nat :=
  let E:=ringEdges a b c d
  ((List.range 6).filter (fun j=>
    let k:=j+1
    let m:=E.count k+(if k=2 then 4 else 0)
    decide (0<m ∧ m≤5))).length

def mask (a b c d : Nat) : Nat := 2^a+2^b+2^c+2^d

def rotated (s a b c d : Nat) : Nat :=
  mask ((s+a)%12) ((s+b)%12) ((s+c)%12) ((s+d)%12)

def parityClass (a b c d : Nat) : Bool :=
  a%2==b%2 && a%2==c%2 && a%2==d%2

def arcClass (a b c d : Nat) : Bool :=
  (List.range 12).any (fun s=>mask a b c d==rotated s 0 1 2 3)

def separatedClass (a b c d : Nat) : Bool :=
  (List.range 12).any (fun s=>mask a b c d==rotated s 0 2 5 7)

def model (a b c d : Nat) : Bool :=
  parityClass a b c d || arcClass a b c d || separatedClass a b c d

def verdict (a b c d : Nat) : Bool :=
  if a<b ∧ b<c ∧ c<d then (rareCount a b c d==2)==model a b c d else true

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- The outermost index is kept on separate pages so that no native compiler
or external decision axiom is needed to verify all 495 genuine four-subsets. -/
def page (a : Nat) : Bool :=
  (List.range 12).all (fun b=>(List.range 12).all (fun c=>(List.range 12).all (verdict a b c)))

theorem certified : ∀a : Fin 12,page a.val=true := by decide

theorem classified {a b c d : Nat} (order : a<b ∧ b<c ∧ c<d) (last : d<12) :
    rareCount a b c d=2 ↔ model a b c d=true := by
  have ha : a<12 := Nat.lt_trans order.1 (Nat.lt_trans order.2.1 (Nat.lt_trans order.2.2 last))
  have hb : b<12 := Nat.lt_trans order.2.1 (Nat.lt_trans order.2.2 last)
  have hc : c<12 := Nat.lt_trans order.2.2 last
  have pa := certified ⟨a,ha⟩
  change (List.range 12).all (fun j=>(List.range 12).all (fun k=>(List.range 12).all (verdict a j k)))=true at pa
  have pb:=List.all_eq_true.mp pa b (List.mem_range.mpr hb)
  have pc:=List.all_eq_true.mp pb c (List.mem_range.mpr hc)
  have pd:=List.all_eq_true.mp pc d (List.mem_range.mpr last)
  change verdict a b c d=true at pd
  by_cases f : rareCount a b c d=2 <;> simp [verdict,order,f] at pd ⊢ <;> simp_all

end Erdos132.FiveCircularDeck
#print axioms Erdos132.FiveCircularDeck.certified
#print axioms Erdos132.FiveCircularDeck.classified
