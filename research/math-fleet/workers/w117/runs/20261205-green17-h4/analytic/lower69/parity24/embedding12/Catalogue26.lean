import Embed12Rules

/-! The finite catalogue and the original geometric exclusions imply thirteen red sites in each parity. -/
namespace Green17Embed12.Catalogue

def population (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => population g n + (if g n then 1 else 0)

theorem pair_count (f : Nat → Bool) (n : Nat) :
    population f (2*n) = population (fun k => f (2*k)) n + population (fun k => f (2*k+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [population,ih]
    omega

structure Local (g : Nat → Bool) : Prop where
  free : ∀ a d : Nat, 0<d → a+2*d<139 → g a=true → g (a+d)=true → g (a+2*d)=true → False
  hit : ∀ a d : Nat, 0<d → a+16*d<139 → ∃ j : Nat, j<17 ∧ g (a+j*d)=true

def half (f : Nat → Bool) (side i : Nat) := f (2*i+side)

theorem half_local (f : Nat → Bool) (m : Coloring f) (side : Nat) (sideBound : side<2) :
    Local (half f side) where
  free a d dp room x y z := by
    apply m.free (2*a+side) (2*d) (by omega) (by omega) x
    · simpa only [half,Nat.mul_add,show 2*a+2*d+side=2*a+side+2*d by omega] using y
    · simpa only [half,Nat.mul_add,show 2*a+2*(2*d)+side=2*a+side+2*(2*d) by omega] using z
  hit a d dp room := by
    obtain ⟨j,hj,hit⟩ := m.hit (2*a+side) (2*d) (by omega) (by omega)
    refine ⟨j,hj,?_⟩
    simpa only [half,Nat.mul_add,Nat.mul_left_comm j 2 d,
      show 2*a+2*(j*d)+side=2*a+side+2*(j*d) by omega] using hit

def mirror (p : List Nat) : List Nat := (p.filter (fun j => decide (j<139))).map (fun j => 138-j)

theorem mirror_mem (p : List Nat) (i : Nat) (room : i<139) : 138-i∈mirror p ↔ i∈p := by
  simp only [mirror,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨j,⟨mem,bound⟩,same⟩
    have eqn : j=i := by omega
    simpa only [eqn] using mem
  · intro mem
    exact ⟨i,⟨mem,room⟩,rfl⟩

def Identifies (g : Nat → Bool) (p : List Nat) : Prop := ∀ i : Nat, i<139 → g i=decide (i∈p)

def Covers (patterns : List (List Nat)) : Prop :=
  ∀ g : Nat → Bool, Local g → g 138=false → population g 139=12 →
    ∃ p∈patterns, Identifies g p

def Excluded (p : List Nat) : Prop := ∀ f : Nat → Bool, Coloring f → Pinned f p → False

theorem thirteen_and_twenty_six (patterns : List (List Nat)) (cover : Covers patterns)
    (exclude : ∀ p∈patterns, Excluded p ∧ Excluded (mirror p))
    (f : Nat → Bool) (m : Coloring f) (lastEven : f 276=false) (lastOdd : f 277=false)
    (evenFloor : 12≤population (half f 0) 139) (oddFloor : 12≤population (half f 1) 139) :
    (13≤population (half f 0) 139 ∧ 13≤population (half f 1) 139) ∧ 26≤population f 278 := by
  have ev : 13≤population (half f 0) 139 := by
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨p,member,shape⟩ := cover (half f 0) (half_local f m 0 (by decide)) lastEven (by omega)
    exact (exclude p member).1 f m (by simpa only [Pinned,Identifies,half,Nat.add_zero] using shape)
  have od : 13≤population (half f 1) 139 := by
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨p,member,shape⟩ := cover (half f 1) (half_local f m 1 (by decide)) lastOdd (by omega)
    apply (exclude p member).2 (reflect f) (reflect_model f m)
    apply mirror_pinned
    intro i room
    simpa only [mirror_mem p i room,half] using shape i room
  refine ⟨⟨ev,od⟩,?_⟩
  have counts := pair_count f 139
  change population f 278=population (half f 0) 139+population (half f 1) 139 at counts
  omega

#print axioms thirteen_and_twenty_six
end Green17Embed12.Catalogue
