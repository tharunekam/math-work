import W51WallFiveReset
import W51SevenHistory
import W51BitParallel

/-! Exact optimality at depth five. Nine explicit starting stacks
suffice to distinguish every spatial word of length 18. The ordinary
kernel checks all 262144 words in parallel Boolean bit planes.
The semantic lemmas identify every lane with its actual five-stage
inverse-stack dynamics. -/
namespace W51.WallFiveMinimum

open W51.WallCascade W51.WallFiveReset W51.BitParallel

abbrev PPair := Nat × Nat

def liftBit (b : Bool) : Nat := if b then mask 18 else 0
def liftStack (ss : List Pair) := ss.map fun s => (liftBit s.1,liftBit s.2)
def project (i : Nat) (ss : List PPair) := ss.map fun s => (s.1.testBit i,s.2.testBit i)

def pDispatch : List PPair → Nat → List PPair
  | [],_ => []
  | (l,c)::ss,y => (c,y ^^^ (c ||| l))::pDispatch ss c

def pRun : List Nat → List PPair → List PPair
  | [],s => s
  | y::ys,s => pRun ys (pDispatch s y)

def planes : Nat → Nat → List Nat
  | _,0 => []
  | a,n+1 => inputPlane 18 a::planes (a+1) n

private theorem project_lift (i : Nat) (hi : i<2^18) (s : List Pair) :
    project i (liftStack s)=s := by
  induction s with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨l,c⟩
    cases l <;> cases c <;> simp [project,liftStack,liftBit,mask_value 18 i hi] at ih ⊢ <;> exact ih

private theorem one_step (i : Nat) (ss : List PPair) (y : Nat) :
    project i (pDispatch ss y)=dispatch (project i ss) (y.testBit i) := by
  induction ss generalizing y with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨l,c⟩
    change (c.testBit i,(y ^^^ (c ||| l)).testBit i)::project i (pDispatch ss c)=
      (c.testBit i,xor (y.testBit i) (c.testBit i || l.testBit i))::dispatch (project i ss) (c.testBit i)
    rw [Nat.testBit_xor,Nat.testBit_or,ih]

private theorem many_steps (i : Nat) (ys : List Nat) (ss : List PPair) :
    project i (pRun ys ss)=run (ys.map (fun y => y.testBit i)) (project i ss) := by
  induction ys generalizing ss with
  | nil => rfl
  | cons y ys ih =>
    change project i (pRun ys (pDispatch ss y))=run _ (dispatch (project i ss) (y.testBit i))
    rw [ih,one_step]

private theorem read_word (i a : Nat) (hi : i<2^18) (xs : List Bool)
    (agree : ∀ j, j<xs.length → i.testBit (a+j)=xs.getD j false) :
    (planes a xs.length).map (fun y => y.testBit i)=xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have head : i.testBit a=x := agree 0 (by simp)
    change (inputPlane 18 a).testBit i::(planes (a+1) xs.length).map (fun y => y.testBit i)=x::xs
    rw [variable_value _ _ _ hi,head]
    apply congrArg (List.cons x)
    apply ih
    intro j hj
    rw [show a+1+j=a+(j+1) by omega]
    exact agree (j+1) (by change j+1<xs.length+1; omega)

def distance : List PPair → List PPair → Nat
  | (l,c)::ss,(r,d)::ts => (l ^^^ r) ||| ((c ^^^ d) ||| distance ss ts)
  | _,_ => 0

theorem zero_of_equal (i : Nat) (s t : List PPair) (e : project i s=project i t) :
    (distance s t).testBit i=false := by
  induction s generalizing t with
  | nil => simp [distance]
  | cons p s ih =>
    cases t with
    | nil => simp [distance]
    | cons q t =>
      rcases p with ⟨l,c⟩
      rcases q with ⟨r,d⟩
      have a := List.cons.inj e
      have h1 : l.testBit i=r.testBit i := congrArg Prod.fst a.1
      have h2 : c.testBit i=d.testBit i := congrArg Prod.snd a.1
      change ((l ^^^ r) ||| ((c ^^^ d) ||| distance s t)).testBit i=false
      rw [Nat.testBit_or,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_xor,h1,h2,ih t a.2]
      cases r.testBit i <;> cases d.testBit i <;> rfl

def stack (n : Nat) : Nat → List Pair
  | 0 => []
  | k+1 => (n.testBit (2*k+1),n.testBit (2*k))::stack n k

def initial (n : Nat) := (stack n 5).reverse
def images (n : Nat) := pRun (planes 0 18) (liftStack (initial n))
def witnesses := [714,136,277,89,324,326,37,20]
def packet : List Nat → Nat
  | [] => 0
  | x::xs => distance (images 0) (images x) ||| packet xs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_lanes : packet witnesses=mask 18 := by decide +kernel

theorem initial_length (x : Nat) : (initial x).length=5 := by
  simp only [initial,List.length_reverse,stack,List.length_cons,List.length_nil]

def encoding (xs : List Bool) := W51.SevenHistory.pack (fun j => xs.getD j false) 18 0

theorem encoding_bound (xs : List Bool) : encoding xs<2^18 := W51.SevenHistory.packed_bound _ _ _

theorem encoding_bit (xs : List Bool) (j : Nat) (hj : j<18) :
    (encoding xs).testBit j=xs.getD j false := by
  simpa only [Nat.zero_add] using W51.SevenHistory.packed_value (fun h => xs.getD h false) 18 0 j hj

theorem final_input (xs : List Bool) (size : xs.length=18) (b : Bool) (z : Nat) :
    project (encoding xs) (pDispatch (images z) (liftBit b))=run (xs++[b]) (initial z) := by
  let i := encoding xs
  have hi := encoding_bound xs
  have eq (j : Nat) (hj : j<xs.length) : i.testBit (0+j)=xs.getD j false := by
    rw [Nat.zero_add]
    exact encoding_bit xs j (by omega)
  have bits := read_word i 0 hi xs eq
  rw [size] at bits
  change project i (pDispatch (images z) (liftBit b))=_
  rw [one_step,images,many_steps,bits,project_lift i hi,append_run]
  cases b <;> simp [liftBit,mask_value 18 i hi,run]

private theorem no_diff (i : Nat) (zs : List Nat) (h : ∀ x, project i (images 0)=project i (images x)) :
    (packet zs).testBit i=false := by
  induction zs with
  | nil => simp [packet]
  | cons z zs ih =>
    rw [packet,Nat.testBit_or,zero_of_equal _ _ _ (h z),ih] <;> rfl

def Resets (xs : List Bool) : Prop :=
  ∀ a b : List Pair, a.length=5 → b.length=5 → run xs a=run xs b

theorem excludes_eighteen (xs : List Bool) (size : xs.length=18) : ¬Resets xs := by
  intro reset
  let i := W51.SevenHistory.pack (fun j => xs.getD j false) 18 0
  have hi : i<2^18 := W51.SevenHistory.packed_bound _ _ _
  have eq (j : Nat) (hj : j<xs.length) : i.testBit (0+j)=xs.getD j false := by
    rw [Nat.zero_add]
    simpa only [Nat.zero_add] using W51.SevenHistory.packed_value (fun h => xs.getD h false) 18 0 j (by omega)
  have bits := read_word i 0 hi xs eq
  rw [size] at bits
  have same (z : Nat) : project i (images 0)=project i (images z) := by
    unfold images
    rw [many_steps,many_steps,bits,project_lift i hi,project_lift i hi]
    exact reset _ _ (initial_length 0) (initial_length z)
  have dead := no_diff i witnesses same
  rw [all_lanes,mask_value _ _ hi] at dead
  contradiction

theorem shortest (xs : List Bool) (reset : Resets xs) : 19≤xs.length := by
  by_cases short : xs.length<19
  · exfalso
    let suffix := List.replicate (18-xs.length) false
    apply excludes_eighteen (xs++suffix) (by simp only [List.length_append,suffix,List.length_replicate]; omega)
    intro a b ha hb
    rw [append_run,append_run,reset a b ha hb]
  · omega

theorem attained : ∃ xs : List Bool, xs.length=19 ∧ Resets xs := by
  refine ⟨word 1,rfl,?_⟩
  exact closes 1

#print axioms all_lanes
#print axioms final_input
#print axioms excludes_eighteen
#print axioms shortest
#print axioms attained
end W51.WallFiveMinimum
