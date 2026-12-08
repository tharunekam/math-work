module
prelude
public import Init.Data.List.Perm
public import Init.Data.List.Sort.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Init.RCases
public import Init.Omega
public section

/-! Finite path decomposition for an injective choice of decreasing children. -/
namespace Erdos1052.Support53791.Tail.Forest.Core

structure Chain where
  leaf : Nat
  later : List Nat

def Chain.vertices (c : Chain) := c.leaf::c.later

def Closed (vertices : List Nat) (child : Nat → Option Nat) : Prop :=
  ∀ p ∈ vertices, ∀ q, child p = some q → q ∈ vertices ∧ q < p

def UniqueParent (vertices : List Nat) (child : Nat → Option Nat) : Prop :=
  ∀ p ∈ vertices, ∀ r ∈ vertices, ∀ q, child p = some q → child r = some q → p = r

/-- Each vertex after the boundary leaf chooses its immediate predecessor. -/
def Ascends (child : Nat → Option Nat) (p : Nat) : List Nat → Prop
  | [] => True
  | q :: qs => child q = some p ∧ Ascends child q qs

private structure DownPath where
  top : Nat
  lower : List Nat

private def DownPath.vertices (c : DownPath) := c.top::c.lower

private def Complete (child : Nat → Option Nat) (p : Nat) : List Nat → Prop
  | [] => child p = none
  | q::qs => child p = some q ∧ Complete child q qs

private theorem internal_parent {child p qs} (h : Complete child p qs) {q : Nat} (hq : q ∈ qs) :
    ∃ r ∈ p::qs, child r = some q := by
  induction qs generalizing p with
  | nil => simp at hq
  | cons y ys ih =>
    rcases List.mem_cons.mp hq with e|m
    · subst q; exact ⟨p,by simp,h.1⟩
    · obtain ⟨r,hr,edge⟩ := ih h.2 m
      exact ⟨r,List.mem_cons_of_mem _ hr,edge⟩

private theorem partition_sorted (xs : List Nat) (child : Nat → Option Nat)
    (order : xs.Pairwise (fun x y => y ≤ x)) (distinct : xs.Nodup)
    (closed : Closed xs child) (unique : UniqueParent xs child) :
    ∃ cs : List DownPath, xs.Perm (cs.flatMap DownPath.vertices) ∧
      ∀ c ∈ cs, Complete child c.top c.lower := by
  induction xs with
  | nil => exact ⟨[],.rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨outer,sorted⟩ := List.pairwise_cons.mp order
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have cl : Closed ps child := by
      intro r hr q edge
      obtain ⟨m,lt⟩ := closed r (List.mem_cons_of_mem _ hr) q edge
      have le := outer r hr
      exact ⟨(List.mem_cons.mp m).resolve_left (by omega),lt⟩
    have un : UniqueParent ps child := fun r hr v hv q er ev =>
      unique r (List.mem_cons_of_mem _ hr) v (List.mem_cons_of_mem _ hv) q er ev
    obtain ⟨cs,perm,valid⟩ := ih sorted nd cl un
    cases edge : child p with
    | none =>
      refine ⟨{ top:=p, lower:=[] }::cs, ?_, ?_⟩
      · exact perm.cons p
      · intro c hc
        rcases List.mem_cons.mp hc with h|h
        · cases h; exact edge
        · exact valid c h
    | some q =>
      have bound := closed p (by simp) q edge
      have qm : q ∈ ps := (List.mem_cons.mp bound.1).resolve_left (by have := bound.2; omega)
      obtain ⟨c,hc,m⟩ := List.mem_flatMap.mp (perm.mem_iff.mp qm)
      have top : q = c.top := by
        rcases List.mem_cons.mp m with e|inside
        · exact e
        · obtain ⟨r,hr,other⟩ := internal_parent (valid c hc) inside
          have rm : r ∈ ps := perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨c,hc,hr⟩)
          have same := unique p (by simp) r (List.mem_cons_of_mem _ rm) q edge other
          exact False.elim (fresh (same ▸ rm))
      obtain ⟨before,after,csEq,_⟩ := List.eq_append_cons_of_mem hc
      let newer : DownPath := ⟨p,c.vertices⟩
      refine ⟨before ++ newer::after, ?_, ?_⟩
      · rw [csEq, List.flatMap_append, List.flatMap_cons] at perm
        rw [List.flatMap_append,List.flatMap_cons]
        exact List.perm_cons_append_cons p perm
      · intro k mem
        rcases List.mem_append.mp mem with hm|hm
        · exact valid k (csEq ▸ List.mem_append_left _ hm)
        · rcases List.mem_cons.mp hm with hk|hk
          · cases hk; exact ⟨top ▸ edge,valid c hc⟩
          · exact valid k (csEq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hk))

private def upward (p : Nat) : List Nat → Chain
  | [] => ⟨p,[]⟩
  | q::qs =>
    let c := upward q qs
    ⟨c.leaf,c.later ++ [p]⟩

private def last (p : Nat) : List Nat → Nat
  | [] => p
  | q::qs => last q qs

private theorem last_append (p x : Nat) (xs : List Nat) : last p (xs++[x]) = x := by
  induction xs generalizing p with
  | nil => rfl
  | cons q qs ih => exact ih q

private theorem ascent_append {child p xs x} (h : Ascends child p xs)
    (edge : child x = some (last p xs)) : Ascends child p (xs++[x]) := by
  induction xs generalizing p with
  | nil => exact ⟨edge,True.intro⟩
  | cons q qs ih => exact ⟨h.1,ih h.2 edge⟩

private theorem upward_valid {p qs child} (v : Complete child p qs) :
    let c := upward p qs
    child c.leaf = none ∧ Ascends child c.leaf c.later ∧ last c.leaf c.later = p := by
  induction qs generalizing p with
  | nil => exact ⟨v,True.intro,rfl⟩
  | cons q qs ih =>
    obtain ⟨root,asc,ends⟩ := ih v.2
    have edge : child p = some (last (upward q qs).leaf (upward q qs).later) := by
      rw [ends]
      exact v.1
    exact ⟨root,ascent_append asc edge,last_append _ _ _⟩

private theorem upward_vertices (p : Nat) (qs : List Nat) :
    (upward p qs).vertices = (p::qs).reverse := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih =>
    rw [List.reverse_cons]
    exact congrArg (· ++ [p]) (ih q)

private def ascendPath (c : DownPath) := upward c.top c.lower

private theorem upward_perm (cs : List DownPath) :
    (cs.flatMap DownPath.vertices).Perm ((cs.map ascendPath).flatMap Chain.vertices) := by
  induction cs with
  | nil => exact .rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.flatMap_cons,ascendPath,upward_vertices]
    exact (List.reverse_perm c.vertices).symm.append ih

/-- Every large vertex occurs exactly once in a finite chain. Each chain starts
where no smaller child was selected, and every following parent selects the
preceding vertex. -/
theorem decompose (vertices : List Nat) (child : Nat → Option Nat)
    (distinct : vertices.Nodup) (closed : Closed vertices child) (unique : UniqueParent vertices child) :
    ∃ cs : List Chain, vertices.Perm (cs.flatMap Chain.vertices) ∧
      ∀ c ∈ cs, child c.leaf = none ∧ Ascends child c.leaf c.later := by
  let cmp (p q : Nat) := decide (q ≤ p)
  let xs := vertices.mergeSort cmp
  have perm : xs.Perm vertices := List.mergeSort_perm vertices cmp
  have ord : xs.Pairwise (fun x y => y ≤ x) := by
    have trans (p q r : Nat) (pq : cmp p q) (qr : cmp q r) : cmp p r :=
      decide_eq_true (Nat.le_trans (of_decide_eq_true qr) (of_decide_eq_true pq))
    have total (p q : Nat) : cmp p q || cmp q p := by
      simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; omega
    simpa [xs,cmp] using (List.pairwise_mergeSort (le:=cmp) trans total vertices)
  have cl : Closed xs child := by
    intro p hp q edge
    have h := closed p (perm.mem_iff.mp hp) q edge
    exact ⟨perm.mem_iff.mpr h.1,h.2⟩
  have un : UniqueParent xs child := fun p hp r hr q e₁ e₂ =>
    unique p (perm.mem_iff.mp hp) r (perm.mem_iff.mp hr) q e₁ e₂
  obtain ⟨ds,dperm,dvalid⟩ := partition_sorted xs child ord (perm.nodup_iff.mpr distinct) cl un
  refine ⟨ds.map ascendPath,perm.symm.trans (dperm.trans (upward_perm ds)), ?_⟩
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have h := upward_valid (dvalid d hd)
  exact ⟨h.1,h.2.1⟩

end Erdos1052.Support53791.Tail.Forest.Core
