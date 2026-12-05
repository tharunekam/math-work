module
prelude
public import ListTripleBridge
public import Init.Data.List.Count
public import Init.Data.List.Perm
public import Init.Omega

@[expose] public section
namespace Erdos41.TwoSheetBose

/-- Cyclic unordered triple uniqueness, written on arbitrary natural
representatives of the residues. -/
def ResidueUnique (N : Nat) (base : Nat → Prop) : Prop :=
  ∀ u v : List Nat, (∀x∈u,base (x%N)) → (∀x∈v,base (x%N)) →
    u.length=3 → v.length=3 → u.sum%N=v.sum%N →
    (u.map (fun x => x%N)).Perm (v.map (fun x => x%N))

def lower (lo hi x : Nat) := if x=hi then lo else x

private theorem lower_sum (lo N : Nat) (xs : List Nat) :
    xs.sum=(xs.map (lower lo (lo+N))).sum+N*xs.count (lo+N) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases Classical.em (x=lo+N) with eq|ne
    · subst x
      simp only [List.sum_cons,List.map_cons,List.count_cons_self,Nat.mul_add,Nat.mul_one]
      simp [lower]
      omega
    · simp only [List.sum_cons,List.map_cons,List.count_cons_of_ne ne]
      simp [lower,ne]
      omega

private theorem count_lower (lo hi : Nat) (neq : lo≠hi) (xs : List Nat) :
    (xs.map (lower lo hi)).count lo=xs.count lo+xs.count hi := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases Classical.em (x=hi) with e|ne
    · subst x
      simp [lower,Ne.symm neq,List.count_cons_of_ne,ih]
      omega
    · simp only [List.map_cons,show lower lo hi x=x by simp [lower,ne],List.count_cons_of_ne ne]
      rcases Classical.em (x=lo) with f|nf
      · subst x; simp [ih]; omega
      · simp [List.count_cons_of_ne nf,ih]

private theorem count_other (lo hi z : Nat) (a : lo≠z) (b : hi≠z) (xs : List Nat) :
    (xs.map (lower lo hi)).count z=xs.count z := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases Classical.em (x=hi) with e|ne
    · subst x
      simp [lower,List.count_cons_of_ne a,List.count_cons_of_ne b,ih]
    · simp only [List.map_cons,show lower lo hi x=x by simp [lower,ne],List.count_cons,ih]

/-- Any one doubled residue fiber preserves ordinary B₃. Every other
residue has its one prescribed lift. The lower representative may itself
already be the upper sheet for any singly occupied fiber. -/
theorem one_twin (N lo : Nat) (pos : 0<N) (P base : Nat → Prop) (principal : Nat → Nat)
    (unique : ResidueUnique N base) (resides : ∀a,P a → base (a%N))
    (lift : ∀a,P a → lower lo (lo+N) a=principal (a%N)) :
    ListTripleBridge.Unique P := by
  intro u v hu hv lu lv eq
  have modp := unique u v (fun a ha => resides a (hu a ha)) (fun a ha => resides a (hv a ha))
    lu lv (congrArg (fun z => z%N) eq)
  have moved (xs : List Nat) (ok : ∀a∈xs,P a) :
      xs.map (lower lo (lo+N))=(xs.map (fun a => a%N)).map principal := by
    rw [List.map_map]
    exact List.map_congr_left (fun a ha => lift a (ok a ha))
  have low : (u.map (lower lo (lo+N))).Perm (v.map (lower lo (lo+N))) := by
    rw [moved u hu,moved v hv]
    exact modp.map principal
  have s1 := lower_sum lo N u
  have s2 := lower_sum lo N v
  have lowSum := low.sum_nat
  have mul : N*u.count (lo+N)=N*v.count (lo+N) := by omega
  have high := Nat.eq_of_mul_eq_mul_left pos mul
  have different : lo≠lo+N := by omega
  apply List.perm_iff_count.mpr
  intro z
  rcases Classical.em (z=lo+N) with zhi|nzhi
  · exact zhi ▸ high
  rcases Classical.em (z=lo) with zlo|nzlo
  · subst z
    have c := low.count_eq lo
    rw [count_lower lo (lo+N) different,count_lower lo (lo+N) different] at c
    omega
  · have c := low.count_eq z
    rw [count_other lo (lo+N) z (Ne.symm nzlo) (Ne.symm nzhi),
      count_other lo (lo+N) z (Ne.symm nzlo) (Ne.symm nzhi)] at c
    exact c

/-- Any two doubled fibers repeat the positive difference N, violating
the actual ordinary three-sum uniqueness condition. -/
theorem two_twins_forbidden (N a b : Nat) (pos : 0<N) (ne : a≠b) (P : Nat → Prop)
    (pa : P a) (pb : P b) (qa : P (a+N)) (qb : P (b+N)) : ¬ListTripleBridge.Unique P := by
  intro uniq
  have left : ∀x∈[a,a,b+N],P x := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with e|e|e <;> subst x <;> assumption
  have right : ∀x∈[a,a+N,b],P x := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with e|e|e <;> subst x <;> assumption
  have p := uniq _ _ left right rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have part := p.cons_inv.mem_iff.mp (show a∈[a,b+N] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at part
  omega

def bit : Bool → Int
  | false => 0
  | true => 1

/-- Three positive and two negative independent sheet bits realize every
integer carry adjustment which occurs between two periods. -/
theorem carry_bits (j : Int) (lo : -2≤j) (hi : j≤3) :
    ∃a b c d e, bit a+bit b+bit c-bit d-bit e=j := by
  rcases (show j= -2 ∨ j= -1 ∨ j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with h|h|h|h|h|h
  · subst j; exact ⟨false,false,false,true,true,rfl⟩
  · subst j; exact ⟨false,false,false,true,false,rfl⟩
  · subst j; exact ⟨false,false,false,false,false,rfl⟩
  · subst j; exact ⟨true,false,false,false,false,rfl⟩
  · subst j; exact ⟨true,true,false,false,false,rfl⟩
  · subst j; exact ⟨true,true,true,false,false,rfl⟩

theorem ordinary_witness (N x y z u v target j : Int) (lo : -2≤j) (hi : j≤3)
    (witness : x+y+z-u-v+j*N=target) :
    ∃a b c d e,(x+bit a*N)+(y+bit b*N)+(z+bit c*N)=
      target+(u+bit d*N)+(v+bit e*N) := by
  obtain ⟨a,b,c,d,e,carry⟩ := carry_bits j lo hi
  have m := congrArg (fun w : Int => w*N) carry
  simp only [Int.add_mul,Int.sub_mul] at m
  exact ⟨a,b,c,d,e,by omega⟩

end Erdos41.TwoSheetBose
#print axioms Erdos41.TwoSheetBose.one_twin
#print axioms Erdos41.TwoSheetBose.two_twins_forbidden
#print axioms Erdos41.TwoSheetBose.carry_bits
#print axioms Erdos41.TwoSheetBose.ordinary_witness
