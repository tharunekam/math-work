import W51WallPeriodicCompletion

/-! On a temporally periodic western half, a pair of neighboring
columns is determined for westward propagation by the current column
and its OR with the eastern column. In chronological order the three
possible symbols omit the pair 1,0. This gives an explicit Fibonacci
bound on the onset plus period of the spatial tail, simultaneously
at all ages. The first pair uses two physical columns. -/
namespace W51.WallPeriodicSpatial

open W51.ForcedHalf W51.WallPeriodicGap

def digit (center east : Bool) : Nat := if center then 2 else if east then 1 else 0
def read (X : Nat → Nat → Bool) (j t : Nat) := digit (X t (j+1)) (X t j)
def profile (X : Nat → Nat → Bool) (j t : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => read X j t :: profile X j (t+1) n

private theorem fields {a b c d : Bool} (eq : digit a b=digit c d) :
    a=c ∧ (a || b)=(c || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [digit]

private theorem successor {w X} (ex : Evolves w X) (j t : Nat)
    (one : read X j t=1) : read X j (t+1)≠0 := by
  have turn (c e x : Bool) (h : digit c e=1) : xor c (e || x)=true := by
    cases c <;> cases e <;> cases x <;> simp_all [digit]
  have black : X (t+1) j=true := by
    cases j with
    | zero => exact (ex.1 t).trans (turn _ _ _ one)
    | succ j => exact (ex.2 t j).trans (turn _ _ _ one)
  unfold read
  rw [black]
  cases X (t+1) (j+1) <;> decide

def words : Nat → Bool → List (List Nat)
  | 0,_ => [[]]
  | n+1,short =>
    let all := words n false
    let live := (words n true).map (1 :: ·) ++ all.map (2 :: ·)
    if short then live else all.map (0 :: ·) ++ live

private theorem accepts {w X} (ex : Evolves w X) (j t n : Nat) (short : Bool)
    (legal : short=true → read X j t≠0) : profile X j t n ∈ words n short := by
  induction n generalizing t short with
  | zero => simp [words,profile]
  | succ n ih =>
    let x := read X j t
    have values : x=0 ∨ x=1 ∨ x=2 := by
      dsimp only [x,read]
      cases X t (j+1) <;> cases X t j <;> decide
    have all := ih (t+1) false (fun h => Bool.noConfusion h)
    rcases values with zero | one | two
    · have off : short=false := by
        cases short <;> simp_all
      change read X j t=0 at zero
      rw [off,profile,zero,words]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,all,rfl⟩)
    · change read X j t=1 at one
      have live := ih (t+1) true (fun _ => successor ex j t one)
      rw [profile,one]
      have member : (1 :: profile X j (t+1) n) ∈
          (words n true).map (1 :: ·) ++ (words n false).map (2 :: ·) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨_,live,rfl⟩)
      cases short with
      | false => exact List.mem_append_right _ member
      | true => exact member
    · change read X j t=2 at two
      rw [profile,two]
      have member : (2 :: profile X j (t+1) n) ∈
          (words n true).map (1 :: ·) ++ (words n false).map (2 :: ·) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_,all,rfl⟩)
      cases short with
      | false => exact List.mem_append_right _ member
      | true => exact member

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1)+fib n

theorem word_counts (n : Nat) :
    (words n false).length=fib (2*n+2) ∧ (words n true).length=fib (2*n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have one : fib (2*n+3)=fib (2*n+2)+fib (2*n+1) := rfl
    have two : fib (2*n+4)=fib (2*n+3)+fib (2*n+2) := rfl
    simp only [words,List.length_append,List.length_map,ih.1,ih.2,
      show 2*(n+1)+2=2*n+4 by omega,show 2*(n+1)+1=2*n+3 by omega,two,one]
    omega

private theorem read_index {X : Nat → Nat → Bool} {a b t n : Nat}
    (eq : profile X a t n=profile X b t n) (i : Nat) (hi : i<n) :
    read X a (t+i)=read X b (t+i) := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    obtain ⟨first,tail⟩ := List.cons.inj eq
    cases i with
    | zero => exact first
    | succ i =>
      have res := ih tail i (by omega)
      simpa only [show t+1+i=t+(i+1) by omega] using res

private theorem propagate {w X} (ex : Evolves w X) (a b : Nat)
    (same : ∀ t, read X a t=read X b t) :
    ∀ t, read X (a+1) t=read X (b+1) t := by
  intro t
  have here := fields (same t)
  have next := (fields (same (t+1))).1
  have inv (u v z : Bool) (h : u=xor v z) : v=xor u z := by
    cases u <;> cases v <;> cases z <;> simp_all
  have l := inv _ _ _ (ex.2 t a)
  have r := inv _ _ _ (ex.2 t b)
  unfold read
  rw [l,r,next,here.2,here.1]

private theorem pigeon {α : Type} (xs : List α) (f : Nat → α) (mem : ∀ i, f i∈xs) :
    ∃ a b, a<b ∧ b≤xs.length ∧ f a=f b := by
  classical
  apply Classical.byContradiction
  intro none
  let indices := List.range (xs.length+1)
  have nd : (indices.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro a b _ hb less eq
    exact none ⟨a,b,less,by have bound := List.mem_range.mp hb; omega,eq⟩
  have size := nd.length_le_of_subset (l₂:=xs) (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact mem i)
  simp [indices] at size

/-- Some spatial pair of columns repeats among the first Fibonacci-many
positions; the same offset then repeats forever westward at every age. -/
theorem spatial_tail {w X} (ex : Evolves w X) (p : Nat) (pos : 0<p)
    (per : ∀ j, Periodic p (fun t => X t j)) :
    ∃ a b, a<b ∧ b≤fib (2*p+2) ∧ ∀ t k, X t (a+k+1)=X t (b+k+1) := by
  let f := fun j => profile X j 0 p
  obtain ⟨a,b,lt,bound,eq⟩ := pigeon (words p false) f (fun j => accepts ex j 0 p false (fun h => Bool.noConfusion h))
  have clocks (j : Nat) : Periodic p (read X j) := by
    intro t
    unfold read
    rw [per (j+1),per j]
  have first (t : Nat) : read X a t=read X b t := by
    rw [reduce_phase pos (clocks a) t,reduce_phase pos (clocks b) t]
    simpa only [Nat.zero_add] using read_index eq (t%p) (Nat.mod_lt t pos)
  have later (k : Nat) : ∀ t, read X (a+k) t=read X (b+k) t := by
    induction k with
    | zero => exact first
    | succ k ih => exact propagate ex _ _ ih
  refine ⟨a,b,lt,?_,fun t k => (fields (later k t)).1⟩
  rwa [(word_counts p).1] at bound

theorem profile_mem {w X} (ex : Evolves w X) (j t n : Nat) :
    profile X j t n∈words n false :=
  accepts ex j t n false (fun h => Bool.noConfusion h)

theorem index_collision {α : Type} (xs : List α) (f : Nat → α) (mem : ∀ i, f i∈xs) :
    ∃ a b, a<b ∧ b≤xs.length ∧ f a=f b := pigeon xs f mem

/-- The same periodic completion has a uniformly recurrent spatial tail
and bounded white gaps while retaining the entire chosen initial prefix. -/
theorem complete_tail {w X} (ex : Evolves w X) {p : Nat} (wall : Periodic p w)
    (K n : Nat) (pos : 0<n*p) (room : K≤n*p)
    (fit : ∀ i, i<K → w i=true → X i 0≠w (i+1)) (black : ∃ t, w t=true) :
    ∃ Y a b, Evolves w Y ∧ (∀ j, Periodic (n*p) (fun t => Y t j)) ∧
      (∀ t, w t=true → Y t 0≠w (t+1)) ∧ (∀ j, j<K → Y 0 j=X 0 j) ∧
      (∀ T L, ∃ j, L≤j ∧ j<L+2*(n*p) ∧ Y T j=true) ∧
      a<b ∧ b≤fib (2*(n*p)+2) ∧ ∀ t k, Y t (a+k+1)=Y t (b+k+1) := by
  obtain ⟨Y,ey,per,avoids,matches,gaps⟩ := W51.WallPeriodicCompletion.complete ex wall K n pos room fit
  obtain ⟨a,b,lt,bound,spatial⟩ := spatial_tail ey (n*p) pos per
  exact ⟨Y,a,b,ey,per,avoids,matches,gaps black,lt,bound,spatial⟩

#print axioms profile_mem
#print axioms index_collision
#print axioms complete_tail
#print axioms word_counts
#print axioms spatial_tail
end W51.WallPeriodicSpatial
