module
prelude
public import ListTripleBridge
public import Init.ByCases

@[expose] public section
namespace Erdos41.FiniteCenterFold

def side (b x : Nat) : Bool := decide (b ≤ x)

def positive (b : Nat) (xs : List Nat) := xs.filter (side b)
def negative (b : Nat) (xs : List Nat) := xs.filter (fun x => !(side b x))

def distance (b x : Nat) : Nat := if b ≤ x then x-b else b-x
def folded (b x : Nat) : Nat := 4*distance b x + if b ≤ x then 0 else 1

private theorem parts_length (b : Nat) (xs : List Nat) :
    (positive b xs).length+(negative b xs).length=xs.length := by
  simpa [positive,negative] using (List.filter_append_perm (side b) xs).length_eq

private theorem folded_sum (b : Nat) (xs : List Nat) :
    (xs.map (folded b)).sum=4*(xs.map (distance b)).sum+(negative b xs).length := by
  induction xs with
  | nil => simp [negative]
  | cons x xs ih =>
    by_cases h : b≤x <;>
      simp [folded,negative,side,h] at ih ⊢ <;> omega

private theorem balance (b : Nat) (xs : List Nat) :
    (xs.map (distance b)).sum+(negative b xs).sum+(positive b xs).length*b =
    (positive b xs).sum+(negative b xs).length*b := by
  induction xs with
  | nil => simp [positive,negative]
  | cons x xs ih =>
    by_cases h : b≤x <;>
      simp [positive,negative,side,distance,h,Nat.succ_mul] at ih ⊢ <;> omega

private theorem pos_id (b : Nat) (xs : List Nat) :
    (positive b xs).filter (side b)=positive b xs := by
  apply List.filter_eq_self.mpr
  intro a h
  exact (List.mem_filter.mp h).2

private theorem neg_id (b : Nat) (xs : List Nat) :
    (negative b xs).filter (fun x => !side b x)=negative b xs := by
  apply List.filter_eq_self.mpr
  intro a h
  exact (List.mem_filter.mp h).2

private theorem pos_neg (b : Nat) (xs : List Nat) :
    (negative b xs).filter (side b)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro a h t
  have bad := (List.mem_filter.mp h).2
  change (!side b a)=true at bad
  simp [t] at bad

private theorem neg_pos (b : Nat) (xs : List Nat) :
    (positive b xs).filter (fun x => !side b x)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro a h t
  have pos : side b a=true := (List.mem_filter.mp h).2
  change (!side b a)=true at t
  simp [pos] at t

private theorem member {b : Nat} {u v : List Nat} {x : Nat} (h : x∈positive b u ++ negative b v) :
    x∈u ∨ x∈v := by
  rcases List.mem_append.mp h with h|h
  · exact Or.inl (List.mem_filter.mp h).1
  · exact Or.inr (List.mem_filter.mp h).1

/-- All triples from the parent row retain their unordered uniqueness after
reflection about an arbitrary natural centre and recording the sign modulo four. -/
theorem reflect_triples {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    (b : Nat) (u v : List Nat) (hu : ∀ x∈u, P x) (hv : ∀ x∈v, P x)
    (lu : u.length=3) (lv : v.length=3)
    (e : (u.map (folded b)).sum=(v.map (folded b)).sum) : u.Perm v := by
  have ulen := parts_length b u
  have vlen := parts_length b v
  rw [folded_sum,folded_sum] at e
  have neg : (negative b u).length=(negative b v).length := by omega
  have pos : (positive b u).length=(positive b v).length := by omega
  have ue := balance b u
  have ve := balance b v
  rw [neg,pos] at ue
  have mix := hP (positive b u ++ negative b v) (positive b v ++ negative b u)
    (fun x hx => (member hx).elim (hu x) (hv x))
    (fun x hx => (member hx).elim (hv x) (hu x))
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
    (by rw [List.sum_append_nat,List.sum_append_nat]; omega)
  have pm := mix.filter (side b)
  have nm := mix.filter (fun x => !side b x)
  simp only [List.filter_append,pos_id,pos_neg,List.append_nil] at pm
  simp only [List.filter_append,neg_id,neg_pos,List.nil_append] at nm
  exact (List.filter_append_perm (side b) u).symm.trans
    ((pm.append nm.symm).trans (List.filter_append_perm (side b) v))

private theorem lift_list {P : Nat → Prop} {f : Nat → Nat} (ys : List Nat)
    (h : ∀ y∈ys, ∃ x, P x ∧ f x=y) :
    ∃ xs : List Nat, (∀ x∈xs,P x) ∧ xs.map f=ys := by
  induction ys with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons y ys ih =>
    obtain ⟨x,hx,rfl⟩ := h y (.head _)
    obtain ⟨xs,hxs,eq⟩ := ih (fun t ht => h t (.tail _ ht))
    refine ⟨x::xs,?_,by simp [eq]⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx
    · exact hxs _ hz

/-- A full image-set theorem for the same genuine B₃ predicate, at every centre. -/
theorem image_unique {P : Nat → Prop} (hP : ListTripleBridge.Unique P) (b : Nat) :
    ListTripleBridge.Unique (fun y => ∃ x, P x ∧ folded b x=y) := by
  intro u v hu hv lu lv eq
  obtain ⟨xs,hxs,rfl⟩ := lift_list u hu
  obtain ⟨ys,hys,rfl⟩ := lift_list v hv
  have per := reflect_triples hP b xs ys hxs hys (by simpa using lu) (by simpa using lv) eq
  exact per.map (folded b)

end Erdos41.FiniteCenterFold
