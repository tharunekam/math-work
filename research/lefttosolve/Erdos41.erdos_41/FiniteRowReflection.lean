module
prelude
public import FiniteRowCompletion

@[expose] public section
namespace Erdos41.FiniteRowReflection
open CrossingHorizon ListTripleBridge FiniteRowCompletion

def reflected (M : Nat) (P : Nat → Prop) (y : Nat) := ∃x,P x ∧ y=M-x

private theorem sum_complement (M : Nat) (u : List Nat) (cap : ∀x∈u,x≤M) :
    (u.map (fun x => M-x)).sum+u.sum=M*u.length := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    have top := cap x List.mem_cons_self
    have rest := ih (fun z hz => cap z (List.mem_cons_of_mem _ hz))
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem involution (M : Nat) (u : List Nat) (cap : ∀x∈u,x≤M) :
    (u.map (fun x => M-x)).map (fun x => M-x)=u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,show M-(M-x)=x by have h := cap x List.mem_cons_self; omega,
      ih (fun z hz => cap z (List.mem_cons_of_mem _ hz))]

/-- Reflection in a finite value interval preserves equal-length triple
uniqueness, including triples with repeated summands. -/
theorem unique (P : Nat → Prop) (M : Nat) (valid : Unique P) (cap : ∀x,P x → x≤M) :
    Unique (reflected M P) := by
  intro u v hu hv lu lv sums
  let back := fun x : Nat => M-x
  have bounded (w : List Nat) (in_ : ∀x∈w,reflected M P x) : ∀x∈w,x≤M := by
    intro x hx; obtain ⟨y,_,rfl⟩ := in_ x hx; exact Nat.sub_le _ _
  have support (w : List Nat) (in_ : ∀x∈w,reflected M P x) : ∀a∈w.map back,P a := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := in_ x hx
    have yM := cap y hy
    have eq : back (M-y)=y := by dsimp only [back]; omega
    rwa [eq]
  have left := sum_complement M u (bounded u hu)
  have right := sum_complement M v (bounded v hv)
  rw [lu] at left; rw [lv] at right
  have result := valid (u.map back) (v.map back) (support _ hu) (support _ hv)
    (by simpa only [List.length_map] using lu) (by simpa only [List.length_map] using lv)
    (by dsimp only [back]; omega)
  have twice := result.map back
  change ((u.map (fun x => M-x)).map (fun x => M-x)).Perm ((v.map (fun x => M-x)).map (fun x => M-x)) at twice
  rwa [involution M u (bounded u hu),involution M v (bounded v hv)] at twice

def reverse (f : Nat → Nat) (L i : Nat) := f L-f (L-i)

theorem reverse_row (f : Nat → Nat) (L : Nat) (ord : ∀i,i<L → f i<f (i+1)) (valid : Unique (prefix f L)) :
    (∀i,i<L → reverse f L i<reverse f L (i+1)) ∧ Unique (prefix (reverse f L) L) := by
  have cmp {i j : Nat} (ij : i≤j) (jL : j≤L) : f i≤f j := by
    have r := mono (increasing f L ord) ij
    rwa [agree f L i (by omega),agree f L j jL] at r
  constructor
  · intro i iL
    have order := ord (L-(i+1)) (by omega)
    have top := cmp (i:=L-i) (j:=L) (by omega) (Nat.le_refl _)
    rw [show L-(i+1)+1=L-i by omega] at order
    dsimp only [reverse]; omega
  · apply monotone_unique (unique (prefix f L) (f L) valid ?_)
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := hx
      exact ⟨f (L-i),⟨L-i,by omega,rfl⟩,rfl⟩
    · rintro x ⟨i,iL,rfl⟩; exact cmp iL (Nat.le_refl _)

end Erdos41.FiniteRowReflection
#print axioms Erdos41.FiniteRowReflection.unique
#print axioms Erdos41.FiniteRowReflection.reverse_row
