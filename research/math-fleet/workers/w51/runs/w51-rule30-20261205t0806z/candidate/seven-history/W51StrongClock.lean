import W51RoutedClock
import W51ShortWalk

/-! A strongly connected component with n vertices needs a binary-coding
stride below 6n, with the first tested offset below 2n. Short routes
lead every vertex to one recurring base cycle. After n−1 ticks those
routes have a common period given by that cycle. -/
namespace W51.StrongClock
open W51.FiniteGateGraph

def cycleAt {E : Nat → Nat → Prop} {v p : Nat} (c : Walk E v v p) (t : Nat) : Nat :=
  c.vertex (t%p)

private theorem cycle_step {E : Nat → Nat → Prop} {v p : Nat} (c : Walk E v v p)
    (pos : 0<p) (t : Nat) : E (cycleAt c t) (cycleAt c (t+1)) := by
  have small := Nat.mod_lt t pos
  have dec := Nat.div_add_mod t p
  have eq : t+1=p*(t/p)+(t%p+1) := by omega
  change E (c.vertex (t%p)) (c.vertex ((t+1)%p))
  rw [eq,Nat.mul_add_mod_self_left]
  by_cases interior : t%p+1<p
  · rw [Nat.mod_eq_of_lt interior]
    exact c.step _ small
  · have last : t%p+1=p := by omega
    rw [last,Nat.mod_self,c.first]
    have e : c.vertex (t%p+1)=v := by rw [last,c.last]
    simpa only [e] using c.step _ small

def routed {E : Nat → Nat → Prop} {a v d p : Nat} (w : Walk E a v d)
    (c : Walk E v v p) (t : Nat) : Nat :=
  if t<d then w.vertex t else cycleAt c (t-d)

private theorem routed_start {E : Nat → Nat → Prop} {a v d p : Nat}
    (w : Walk E a v d) (c : Walk E v v p) : routed w c 0=a := by
  by_cases pos : 0<d
  · rw [routed,if_pos pos,w.first]
  · have zero : d=0 := by omega
    subst d
    simp only [routed,Nat.lt_irrefl,if_false,Nat.sub_self,cycleAt,Nat.zero_mod]
    exact c.first.trans (w.last.symm.trans w.first)

private theorem routed_step {E : Nat → Nat → Prop} {a v d p : Nat}
    (w : Walk E a v d) (c : Walk E v v p) (pos : 0<p) (t : Nat) :
    E (routed w c t) (routed w c (t+1)) := by
  unfold routed
  by_cases early : t<d
  · rw [if_pos early]
    by_cases inside : t+1<d
    · rw [if_pos inside]
      exact w.step _ early
    · have last : t+1=d := by omega
      rw [if_neg inside,last,Nat.sub_self]
      have zero : cycleAt c 0=v := by simpa only [cycleAt,Nat.zero_mod] using c.first
      rw [zero]
      have e : w.vertex (t+1)=v := by rw [last,w.last]
      simpa only [e] using w.step t early
  · rw [if_neg early,if_neg (show ¬ t+1<d by omega),show t+1-d=t-d+1 by omega]
    exact cycle_step c pos _

/-- All walks used to witness strong connectivity stay among the n
enumerated vertices. No restriction is imposed on unvisited states. -/
theorem linear_dichotomy (n : Nat) (E : Nat → Nat → Prop) (read : Nat → Bool)
    (connected : ∀ a b, a<n → b<n → ∃ l, ∃ w : Walk E a b l, ∀ i, i≤l → w.vertex i<n)
    (x : Nat → Nat) (bound : ∀ t, x t<n) (actual : ∀ t, E (x t) (x (t+1))) :
    (∃ p, 0<p ∧ p≤n ∧ ∀ t, n-1≤t → read (x (t+p))=read (x t)) ∨
    ∃ v L k, L<6*n ∧ k<2*n ∧ k<L ∧ ∀ bits : Nat → Bool,
      ∃ y : Nat → Nat, y 0=v ∧ (∀ t, E (y t) (y (t+1))) ∧ ∀ j, read (y (j*L+k))=bits j := by
  classical
  have paths (a b : Nat) (ha : a<n) (hb : b<n) :
      ∃ d, d<n ∧ ∃ w : Walk E a b d, ∀ i, i≤d → w.vertex i<n := by
    obtain ⟨l,w,h⟩ := connected a b ha hb
    exact short_walk w h
  let root := x 0
  have root_lt : root<n := bound 0
  let one : Walk E root (x 1) 1 := {
    vertex := x, first := rfl, last := rfl, step := fun i _ => actual i }
  obtain ⟨d,hd,back,valid⟩ := paths (x 1) root (bound 1) root_lt
  let p := 1+d
  let c : Walk E root root p := append one back
  have pos : 0<p := by dsimp only [p]; omega
  have small : p≤n := by dsimp only [p]; omega
  have insideC (i : Nat) (hi : i<p) : c.vertex i<n := by
    change (if i<1 then x i else back.vertex (i-1))<n
    split
    · exact bound i
    · exact valid _ (by dsimp only [p] at hi; omega)
  have reach (a : Fin n) := paths a.val root a.isLt root_lt
  let len (a : Fin n) := Classical.choose (reach a)
  have lengthOK (a : Fin n) : len a<n := (Classical.choose_spec (reach a)).1
  let go (a : Fin n) : Walk E a.val root (len a) :=
    Classical.choose (Classical.choose_spec (reach a)).2
  have safe (a : Fin n) : ∀ i, i≤len a → (go a).vertex i<n :=
    Classical.choose_spec (Classical.choose_spec (reach a)).2
  let route (a : Fin n) := routed (go a) c
  have stays (a : Fin n) (t : Nat) : route a t<n := by
    change (if t<len a then (go a).vertex t else cycleAt c (t-len a))<n
    split
    · exact safe a t (by omega)
    · exact insideC _ (Nat.mod_lt _ pos)
  have repeated (a : Fin n) (t : Nat) (h : n-1≤t) :
      read (route a (t+p))=read (route a t) := by
    have le := lengthOK a
    change read (routed (go a) c (t+p))=read (routed (go a) c t)
    rw [routed,routed,if_neg (show ¬ t+p<len a by omega),if_neg (show ¬ t<len a by omega)]
    unfold cycleAt
    rw [show t+p-len a=(t-len a)+p by omega,Nat.add_mod_right]
  have returns (a b : Nat) (ha : a<n) (hb : b<n) :
      ∃ l, l<n ∧ Nonempty (Walk E a b l) := by
    obtain ⟨l,hl,w,_⟩ := paths a b ha hb
    exact ⟨l,hl,⟨w⟩⟩
  have result := W51.RoutedClock.clock_or_signals pos E read route (fun a => routed_start (go a) c)
    stays (fun a t => routed_step (go a) c pos t) repeated returns x bound actual
  rcases result with per | ⟨v,L,k,hL,hk,off,real⟩
  · exact Or.inl ⟨p,pos,small,per⟩
  · exact Or.inr ⟨v,L,k,by omega,by omega,off,real⟩

theorem bounded_linear_dichotomy (n : Nat) (E : Nat → Nat → Prop) (read : Nat → Bool)
    (connected : ∀ a b, a<n → b<n → ∃ l, ∃ w : Walk E a b l, ∀ i, i≤l → w.vertex i<n)
    (x : Nat → Nat) (bound : ∀ t, x t<n) (actual : ∀ t, E (x t) (x (t+1))) :
    (∃ p, 0<p ∧ p≤n ∧ ∀ t, n-1≤t → read (x (t+p))=read (x t)) ∨
    ∃ v L k, L<6*n ∧ k<2*n ∧ k<L ∧ ∀ bits : Nat → Bool, ∃ y : Nat → Nat,
      y 0=v ∧ (∀ t, y t<n ∧ E (y t) (y (t+1))) ∧ ∀ j, read (y (j*L+k))=bits j := by
  let F (a b : Nat) := E a b ∧ a<n ∧ b<n
  have conn (a b : Nat) (ha : a<n) (hb : b<n) :
      ∃ l, ∃ w : Walk F a b l, ∀ i, i≤l → w.vertex i<n := by
    obtain ⟨l,w,h⟩ := connected a b ha hb
    let lifted : Walk F a b l := {
      vertex := w.vertex, first := w.first, last := w.last
      step := fun i hi => ⟨w.step i hi,h i (by omega),h (i+1) (by omega)⟩ }
    exact ⟨l,lifted,h⟩
  have result := linear_dichotomy n F read conn x bound (fun t => ⟨actual t,bound t,bound (t+1)⟩)
  rcases result with per | ⟨v,L,k,hL,hk,inside,signals⟩
  · exact Or.inl per
  · right
    refine ⟨v,L,k,hL,hk,inside,?_⟩
    intro bits
    obtain ⟨y,hy,move,observed⟩ := signals bits
    exact ⟨y,hy,fun t => ⟨(move t).2.1,(move t).1⟩,observed⟩

#print axioms bounded_linear_dichotomy

#print axioms linear_dichotomy
end W51.StrongClock
