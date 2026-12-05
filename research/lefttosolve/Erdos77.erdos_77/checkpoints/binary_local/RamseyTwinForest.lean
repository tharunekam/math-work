prelude
import RamseyTwinRefine

namespace Erdos77AdaptiveTwins

/-- Each original vertex occupies one fiber. The finite graph below
uses the first n fibers; selectors outside them contribute zero to its order. -/
abbrev Point (T : Nat→Tree) := (i : Nat) × Vertex (T i)

def network (T : Nat→Tree) (G : Nat→Nat→Bool) (x y : Point T) :=
  if h:x.1=y.1 then edge (T y.1) (h ▸ x.2) y.2 else G x.1 y.1

def sumN : Nat → (Nat→Nat) → Nat
  | 0,_ => 0
  | n+1,f => sumN n f+f n

def measure (n : Nat) (T : Nat→Tree) (s : Point T→Bool) :=
  sumN n (fun i => count (T i) (fun x => s ⟨i,x⟩))

def GlobalCap (n : Nat) (T : Nat→Tree) (G : Nat→Nat→Bool) (c : Bool) (k : Nat) :=
  ∀s,Clique (network T G) c s → measure n T s≤k

def inFiber (T : Nat→Tree) (i : Nat) (s : Vertex (T i)→Bool) (x : Point T) :=
  if h:x.1=i then s (h ▸ x.2) else false

private theorem fiber_clique (T : Nat→Tree) (G : Nat→Nat→Bool) (i : Nat) (c : Bool)
    (s : Vertex (T i)→Bool) (localClique : Clique (edge (T i)) c s) :
    Clique (network T G) c (inFiber T i s) := by
  intro x y ne sx sy
  obtain ⟨j,u⟩:=x
  obtain ⟨k,v⟩:=y
  have ji:j=i:=by
    apply Classical.byContradiction
    intro h
    simp [inFiber,h] at sx
  have ki:k=i:=by
    apply Classical.byContradiction
    intro h
    simp [inFiber,h] at sy
  subst j;subst k
  have diff:u≠v:=fun h => ne (congrArg (fun w : Vertex (T i) => (⟨i,w⟩ : Point T)) h)
  have su:s u=true:=by simpa [inFiber] using sx
  have sv:s v=true:=by simpa [inFiber] using sy
  simpa [network] using localClique u v diff su sv

private theorem term_le_sum (n i : Nat) (f : Nat→Nat) (hi:i<n) : f i≤sumN n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN]
    by_cases eq:i=n
    · subst i;omega
    · have z:=ih (by omega);omega

theorem cap_on_fiber (n : Nat) (T : Nat→Tree) (G : Nat→Nat→Bool) (c : Bool) (k i : Nat)
    (global : GlobalCap n T G c k) (hi:i<n) : TreeCap (T i) c k := by
  intro s clique
  let F:=inFiber T i s
  have bound:=global F (fiber_clique T G i c s clique)
  have le:=term_le_sum n i (fun j => count (T j) (fun x => F ⟨j,x⟩)) hi
  have same: (fun x : Vertex (T i) => F ⟨i,x⟩)=s := by
    funext y;simp [F,inFiber]
  rw [same] at le
  exact Nat.le_trans le bound

private theorem sum_le (n : Nat) (f g : Nat→Nat) (bound : ∀i,i<n → f i≤g i) :
    sumN n f≤sumN n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => bound i (by omega))) (bound n (by omega))

theorem weighted_order (n : Nat) (T : Nat→Tree) : sumN n (fun i => leaves (T i))≤
    sumN n (fun i => budget true (T i)*budget false (T i)) :=
  sum_le n _ _ (fun i _ => leaves_le_product (T i))

/-- From n original vertices, arbitrary choices of twin vertices and
their colors at any number of stages can reach at most n*r*b vertices
while the final red and blue clique sizes remain at most r and b. -/
theorem finite_seed_order (n : Nat) (T : Nat→Tree) (G : Nat→Nat→Bool) (r b : Nat)
    (red : GlobalCap n T G true r) (blue : GlobalCap n T G false b) :
    sumN n (fun i => leaves (T i))≤n*(r*b) := by
  have upper:=sum_le n (fun i => leaves (T i)) (fun _ => r*b) (fun i hi =>
    actual_tree_order (T i) r b (cap_on_fiber n T G true r i red hi)
      (cap_on_fiber n T G false b i blue hi))
  have total (m : Nat) : sumN m (fun _ => r*b)=m*(r*b) := by
    induction m with
    | zero => simp [sumN]
    | succ m ih => rw [sumN,ih,Nat.succ_mul]
  rw [total] at upper
  exact upper

def updated (T : Nat→Tree) (p d : (i : Nat)→Vertex (T i)→Bool) := fun i => refine (T i) (p i) (d i)

def parentPoint (T : Nat→Tree) (p d : (i : Nat)→Vertex (T i)→Bool)
    (x : Point (updated T p d)) : Point T := ⟨x.1,ancestor (T x.1) (p x.1) (d x.1) x.2⟩

/-- The reconstructed forest performs the prescribed operation on its
actual graph: every pair with different parental vertices keeps its color. -/
theorem updated_edges (T : Nat→Tree) (G : Nat→Nat→Bool) (p d : (i : Nat)→Vertex (T i)→Bool)
    (x y : Point (updated T p d)) (ne:parentPoint T p d x≠parentPoint T p d y) :
    network (updated T p d) G x y=network T G (parentPoint T p d x) (parentPoint T p d y) := by
  obtain ⟨i,u⟩:=x
  obtain ⟨j,v⟩:=y
  by_cases same:i=j
  · subst j
    have diff:ancestor (T i) (p i) (d i) u≠ancestor (T i) (p i) (d i) v :=
      fun h => ne (congrArg (fun w : Vertex (T i) => (⟨i,w⟩ : Point T)) h)
    simpa [network,parentPoint,updated] using refine_preserves_edges (T i) (p i) (d i) u v diff
  · simp [network,parentPoint,same]

end Erdos77AdaptiveTwins

#print axioms Erdos77AdaptiveTwins.cap_on_fiber
#print axioms Erdos77AdaptiveTwins.weighted_order
#print axioms Erdos77AdaptiveTwins.finite_seed_order
#print axioms Erdos77AdaptiveTwins.updated_edges
