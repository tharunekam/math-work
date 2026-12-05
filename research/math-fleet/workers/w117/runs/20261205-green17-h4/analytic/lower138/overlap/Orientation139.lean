import Qualified139

/-! Reduce the 139-cell eleven-red bound to one oriented inequality on the first 102 cells. -/

namespace Green17Orientation139
open Green17Prefix204 Green17Tight139

def weight : List Int := [4,4,4,4,4,4,4,4,4,3,4,4,3,3,4,3,2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,-1]

def mass (g : Nat → Bool) : Int :=
  ((List.range 32).map fun i => if g i then weight[i]! else 0).sum

def score (f : Nat → Bool) : Int :=
  mass (fun i => f (37+i)) - mass (fun i => f (101-i))

def mirror (f : Nat → Bool) (j : Nat) := f (138-j)

private theorem mass_eq (g h : Nat → Bool) (agree : ∀ i, i<32 → g i=h i) : mass g=mass h := by
  unfold mass
  congr 1
  apply List.map_congr_left
  intro i inside
  rw [agree i (List.mem_range.mp inside)]

theorem score_mirror (f : Nat → Bool) : score (mirror f) = -score f := by
  have l : mass (fun i => mirror f (37+i))=mass (fun i => f (101-i)) := by
    apply mass_eq
    intro i _
    unfold mirror
    congr 1
    omega
  have r : mass (fun i => mirror f (101-i))=mass (fun i => f (37+i)) := by
    apply mass_eq
    intro i bound
    unfold mirror
    congr 1
    omega
  unfold score
  rw [l,r]
  omega

theorem reverse_count (f : Nat → Bool) (s n : Nat) (bound : s+n≤139) :
    count (mirror f) s n=count f (139-(s+n)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have inner := ih (by omega)
    let u := 138-(s+n)
    have before : 139-(s+n)=u+1 := by dsimp [u];omega
    have after : 139-(s+(n+1))=u := by dsimp [u];omega
    have join := count_join f u 1 n
    have first : count f u 1=(if f u then 1 else 0) := by simp [count]
    rw [show 1+n=n+1 by omega,first] at join
    change count (mirror f) s n+(if f (138-(s+n)) then 1 else 0)=_
    rw [inner,before,after]
    change count f (u+1) n+(if f u then 1 else 0)=count f u (n+1)
    rw [join,Nat.add_comm]

theorem original_mirror (f : Nat → Bool) (h : Original f) : Original (mirror f) where
  free a d pos lim x y z := by
    have h1 : 138-(a+2*d)+d=138-(a+d) := by omega
    have h2 : 138-(a+2*d)+2*d=138-a := by omega
    exact h.free (138-(a+2*d)) d pos (by omega) z (by simpa only [h1,mirror] using y)
      (by simpa only [h2,mirror] using x)
  hit a d pos lim := by
    obtain ⟨t,ht,bit⟩ := h.hit (138-(a+16*d)) d pos (by omega)
    refine ⟨16-t,by omega,?_⟩
    have prod : (16-t)*d+t*d=16*d := by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega : t≤16)]
    have eqn : 138-(a+(16-t)*d)=138-(a+16*d)+t*d := by omega
    simpa only [mirror,eqn] using bit

structure Prefix (f : Nat → Bool) : Prop where
  free : ∀ a d, 0<d → a+2*d<102 → f a=true → f (a+d)=true → f (a+2*d)=true → False
  hit : ∀ a d, 0<d → a+16*d<102 → ∃ t : Nat, t<17 ∧ f (a+t*d)=true
  eight : count f 0 102=8
  first : count f 0 17=1
  second : count f 17 17=1
  border : ∀ b, b=0 ∨ b=17 ∨ b=34 → ∀ i, i<3 → f (b+i)=false

theorem prefix_of_ten (f : Nat → Bool) (h : Original f) (cap : count f 0 139≤10) : Prefix f := by
  let m := of_original f h cap
  obtain ⟨l,r,x,y⟩ := edge_bands f m 0 (by decide)
  change count f 102 17=1 at x
  change count f 119 17=1 at y
  have q := m.long 0 (by decide)
  have s : count f 0 119=count f 0 102+count f 102 17 := count_join f 0 102 17
  have u : count f 0 136=count f 0 119+count f 119 17 := count_join f 0 119 17
  have v : count f 0 139=count f 0 136+count f 136 3 := count_join f 0 136 3
  refine ⟨fun a d pos lim => h.free a d pos (by omega),fun a d pos lim => h.hit a d pos (by omega),
    by omega,l,r,?_⟩
  intro b hb i hi
  apply forced_blue f m b _ i hi
  omega

def PositivePrefix : Prop := ∀ f : Nat → Bool, Prefix f → 0<score f

theorem eleven_if_positive (proof : PositivePrefix) (f : Nat → Bool) (h : Original f) :
    11≤count f 0 139 := by
  apply Nat.le_of_not_gt
  intro small
  have cap : count f 0 139≤10 := by omega
  have mc : count (mirror f) 0 139≤10 := by
    rw [reverse_count f 0 139 (by decide)]
    exact cap
  have left := proof f (prefix_of_ten f h cap)
  have right := proof (mirror f) (prefix_of_ten (mirror f) (original_mirror f h) mc)
  rw [score_mirror] at right
  omega

#print axioms score_mirror
#print axioms eleven_if_positive
end Green17Orientation139
