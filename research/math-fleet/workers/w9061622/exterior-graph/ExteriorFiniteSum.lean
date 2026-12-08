module

public import Init

@[expose] public section

namespace Erdos552.ExteriorGraph

/-- Sum of a natural-valued observable over a finite labeled vertex set. -/
def onList {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: l => f a + onList f l

def finiteSum {n : Nat} (f : Fin n → Nat) : Nat := onList f (List.finRange n)

private theorem list_congr {A : Type} (l : List A) {f g : A → Nat} (eq : ∀ a, f a = g a) :
    onList f l = onList g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [onList,eq,ih]

theorem sum_congr {n : Nat} {f g : Fin n → Nat} (eq : ∀ i, f i = g i) : finiteSum f = finiteSum g :=
  list_congr _ eq

private theorem list_add {A : Type} (l : List A) (f g : A → Nat) :
    onList (fun a => f a + g a) l = onList f l + onList g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [onList,ih]; omega

theorem sum_add {n : Nat} (f g : Fin n → Nat) :
    finiteSum (fun a => f a+g a) = finiteSum f + finiteSum g := list_add _ f g

private theorem list_const {A : Type} (l : List A) (k : Nat) : onList (fun _ => k) l = l.length*k := by
  induction l with
  | nil => simp [onList]
  | cons a l ih => simp [onList,ih,Nat.add_mul,Nat.add_comm]

theorem sum_const {n : Nat} (k : Nat) : finiteSum (fun _ : Fin n => k) = n*k := by
  simp [finiteSum,list_const]

private theorem list_scale {A : Type} (l : List A) (k : Nat) (f : A → Nat) :
    onList (fun a => k*f a) l = k*onList f l := by
  induction l with
  | nil => simp [onList]
  | cons a l ih => simp [onList,ih,Nat.mul_add]

theorem sum_scale {n : Nat} (k : Nat) (f : Fin n → Nat) :
    finiteSum (fun a => k*f a) = k*finiteSum f := list_scale _ k f

private theorem list_swap {A B : Type} (l : List A) (s : List B) (f : A → B → Nat) :
    onList (fun a => onList (f a) s) l = onList (fun b => onList (fun a => f a b) l) s := by
  induction l with
  | nil => simp [onList,list_const]
  | cons a l ih => simp only [onList,ih,list_add]

theorem sum_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    finiteSum (fun a => finiteSum (f a)) = finiteSum (fun b => finiteSum (fun a => f a b)) := list_swap _ _ f

private theorem list_delta {A : Type} [DecidableEq A] (l : List A) (a : A) (nd : l.Nodup) :
    onList (fun x => if x=a then 1 else 0) l = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [onList]
  | cons b l ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp nd
    by_cases eq : b=a
    · subst b; simp [onList,ih ht,hb]
    · simp [onList,ih ht,eq,Ne.symm eq]

theorem sum_delta {n : Nat} (a : Fin n) : finiteSum (fun x => if x=a then 1 else 0) = 1 := by
  simp [finiteSum,list_delta _ _ (List.nodup_finRange n)]

end Erdos552.ExteriorGraph
