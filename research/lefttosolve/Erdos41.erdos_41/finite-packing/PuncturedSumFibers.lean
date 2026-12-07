module
prelude
public import ListTripleBridge
public import Init.Data.Nat.Div.Basic
public import Init.Omega

@[expose] public section
namespace Erdos41.PuncturedSumFibers

def UniqueAt (h : Nat) (P : Nat → Prop) : Prop :=
  ∀ u v : List Nat, (∀ x ∈ u, P x) → (∀ x ∈ v, P x) →
    u.length=h → v.length=h → u.sum=v.sum → u.Perm v

/-- The common-sum edges together with the single missed site list exactly
the original sites, with multiplicity. -/
def Punctured (row : List Nat) (r n t : Nat) : Prop :=
  ∃ e : Nat, ∃ edges : List (List Nat), (e::edges.flatten).Perm row ∧
    edges.length=n ∧ ∀ edge ∈ edges, edge.length=r ∧ edge.sum=t

private theorem common_sum (edges : List (List Nat)) (t : Nat)
    (all : ∀ edge ∈ edges, edge.sum=t) : edges.flatten.sum=edges.length*t := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have head := all e (by simp)
    have tail := ih fun l hl => all l (by simp [hl])
    simp only [List.flatten_cons,List.sum_append_nat,List.length_cons,Nat.add_mul,
      Nat.one_mul,head,tail]
    omega

/-- The omitted site is determined by the sum t. -/
theorem missing (row : List Nat) (r n t : Nat) (cover : Punctured row r n t) :
    row.sum-n*t∈row ∧ (row.sum-n*t)+n*t=row.sum := by
  obtain ⟨e,edges,perm,len,ok⟩ := cover
  have inside := perm.mem_iff.mp (List.mem_cons_self : e∈e::edges.flatten)
  have eq := perm.sum_nat
  have sum := common_sum edges t fun l hl => (ok l hl).2
  simp only [List.sum_cons,sum,len] at eq
  have sub : row.sum-n*t=e := by omega
  rw [sub]
  exact ⟨inside,eq⟩

private theorem image_sum (f : Nat → Nat) (n S : Nat) (u : List Nat)
    (law : ∀ t ∈ u, f t+n*t=S) :
    (u.map f).sum+n*u.sum=u.length*S := by
  induction u with
  | nil => simp
  | cons t us ih =>
    have head := law t (by simp)
    have tail := ih (fun x hx => law x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega

private theorem reverse_image (f : Nat → Nat) (n S : Nat) (pos : 0<n) (u : List Nat)
    (law : ∀ t ∈ u, f t+n*t=S) :
    (u.map f).map (fun e => (S-e)/n)=u := by
  induction u with
  | nil => rfl
  | cons t us ih =>
    have head := law t (by simp)
    have sub : S-f t=n*t := by omega
    have tail := ih (fun x hx => law x (by simp [hx]))
    simp only [List.map_cons,sub,Nat.mul_div_cancel_left _ pos,tail]

/-- The whole palette of one-missed-site totals is B_h in every order in
which the original row is B_h. -/
theorem inherits (row : List Nat) (h r n : Nat) (pos : 0<n)
    (unique : UniqueAt h (fun x => x∈row)) :
    UniqueAt h (Punctured row r n) := by
  let f := fun t => row.sum-n*t
  intro u v hu hv lu lv value
  have lawU (t : Nat) (ht : t∈u) : f t+n*t=row.sum := (missing row r n t (hu t ht)).2
  have lawV (t : Nat) (ht : t∈v) : f t+n*t=row.sum := (missing row r n t (hv t ht)).2
  have su := image_sum f n row.sum u lawU
  have sv := image_sum f n row.sum v lawV
  rw [lu,value] at su
  rw [lv] at sv
  have perm := unique (u.map f) (v.map f)
    (by intro x hx; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
        exact (missing row r n t (hu t ht)).1)
    (by intro x hx; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
        exact (missing row r n t (hv t ht)).1)
    (by simpa only [List.length_map] using lu)
    (by simpa only [List.length_map] using lv) (by omega)
  have recovered := perm.map (fun e => (row.sum-e)/n)
  rwa [reverse_image f n row.sum pos u lawU,reverse_image f n row.sum pos v lawV] at recovered

/-- Three equally spaced palette entries would contradict ordinary B₃. -/
theorem no_three (row : List Nat) (r n t k : Nat) (positive : 0<n) (step : 0<k)
    (b3 : UniqueAt 3 (fun x => x∈row))
    (first : Punctured row r n t) (second : Punctured row r n (t+k))
    (third : Punctured row r n (t+k+k)) : False := by
  have inherited := inherits row 3 r n positive b3
  have impossible := ListTripleBridge.rectangle inherited t (t+k) 0 k
    (by simpa only [Nat.add_zero] using first) second
    (by simpa only [Nat.add_zero] using second) third
  omega

end Erdos41.PuncturedSumFibers
#print axioms Erdos41.PuncturedSumFibers.missing
#print axioms Erdos41.PuncturedSumFibers.inherits
#print axioms Erdos41.PuncturedSumFibers.no_three
