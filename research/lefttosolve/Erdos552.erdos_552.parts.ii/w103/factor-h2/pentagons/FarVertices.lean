import EdgePentagons

/-! In the prescribed order bands, only boundedly many vertices can lie beyond distance three. -/
namespace Ramsey552.FarVertices
open Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.GadgetCardinality Ramsey552.TerminalCounting
open Ramsey552.EdgePentagons
variable {V : Type}

/-- Vertices different from u that do not share a neighbor with u. -/
def Defect (G : Graph V) (u x : V) : Prop := x≠u ∧ ¬∃a, G.adj u a ∧ G.adj a x

/-- A nonedge with no three-edge walk between its endpoints. -/
def Candidate (G : Graph V) (u w : V) : Prop :=
  w≠u ∧ ¬G.adj u w ∧ ¬∃a x,G.adj u a ∧ G.adj a x ∧ G.adj x w

private theorem mono (xs : List V) (p q : V → Prop) (h : ∀x,p x → q x) : num xs p≤num xs q := by
  classical
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change (if p x then 1 else 0)+num xs p≤(if q x then 1 else 0)+num xs q
    by_cases hp:p x <;> by_cases hq:q x <;> simp_all <;> omega

private theorem unionCard (xs : List V) (p q : V→Prop) :
    num xs p+num xs q=num xs (fun x => p x ∨ q x)+num xs (fun x => p x ∧ q x) := by
  classical
  unfold num
  rw [← GadgetCardinality.sumAdd,← GadgetCardinality.sumAdd]
  apply sumCongr; intro a _
  by_cases hp:p a <;> by_cases hq:q a <;> simp [hp,hq]

private theorem empty (xs : List V) (p : V→Prop) (h : ∀x,¬p x) : num xs p=0 := by
  classical
  unfold num;rw [sumCongr xs _ (fun _=>0) (fun a _ => if_neg (h a)),sumZero]

private theorem single (xs : Enumeration V) (u : V) : num xs.elems (fun x=>x=u)=1 := by
  classical
  unfold num
  simpa only [if_pos (xs.covers u)] using marker xs.elems u 1 xs.nodup

private theorem common_bound (G : Graph V) (xs : Enumeration V) {a b : V} (diff : a≠b) :
    num xs.elems (fun x => G.adj a x ∧ G.adj b x)≤1 := by
  classical
  by_cases ex : ∃y,G.adj a y ∧ G.adj b y
  · obtain ⟨y,ay,by'⟩ := ex
    have h := mono xs.elems (fun x => G.adj a x ∧ G.adj b x) (fun x=>x=y)
      (fun _ h => G.unique diff h.1 h.2 ay by')
    simpa only [single] using h
  · rw [empty _ _ (fun x h=>ex ⟨x,h⟩)];omega

/-- The complement of a two-step front is exactly a disjoint defect set and a neighborhood. -/
theorem defect_count (G : Graph V) (xs : Enumeration V) (k : Nat)
    (regular : ∀ a, num xs.elems (G.adj a)=k) {u v : V} (uv : G.adj u v) :
    (k-1)*(k-1)+k+num xs.elems (Defect G u)=xs.elems.length := by
  classical
  have partition (x : V) : (¬Front G u v x) ↔ G.adj v x ∨ Defect G u x := by
    constructor
    · intro no
      by_cases vx:G.adj v x
      · exact Or.inl vx
      · apply Or.inr
        refine ⟨fun eq => vx (eq ▸ G.symm uv),?_⟩
        rintro ⟨a,ua,ax⟩
        exact no ⟨fun eq => vx (eq ▸ G.symm uv),a,fun eq => vx (eq ▸ ax),ua,ax⟩
    · rintro (vx|defect) ⟨xu,a,av,ua,ax⟩
      · exact av (G.unique (Ne.symm xu) ua (G.symm ax) uv (G.symm vx))
      · exact defect.2 ⟨a,ua,ax⟩
  have spl := splitCount xs.elems (Front G u v)
  rw [front_card G xs k regular uv,numCongr _ _ _ partition] at spl
  have dis := unionCard xs.elems (G.adj v) (Defect G u)
  have eq : num xs.elems (fun x => G.adj v x ∧ Defect G u x) = 0 :=
    empty _ _ (fun x h => h.2.2 ⟨v,uv,h.1⟩)
  rw [regular,eq] at dis
  omega

def Covered (G : Graph V) (centers : List V) (x : V) : Prop := ∃a∈centers,G.adj a x

private theorem cover_cons (G : Graph V) (a : V) (cs : List V) (x : V) :
    Covered G (a::cs) x ↔ G.adj a x ∨ Covered G cs x := by
  simp [Covered]

private theorem overlap (G : Graph V) (xs : Enumeration V) (a : V) (cs : List V) (fresh : a∉cs) :
    num xs.elems (fun x => G.adj a x ∧ Covered G cs x)≤cs.length := by
  induction cs with
  | nil => rw [empty _ _ (by simp [Covered])]; omega
  | cons b bs ih =>
    have fresh' : a≠b ∧ a∉bs := ⟨fun h => fresh (by simp [h]),fun h => fresh (List.mem_cons_of_mem _ h)⟩
    have pair := common_bound G xs fresh'.1
    have rest := ih fresh'.2
    let p := fun x => G.adj a x ∧ G.adj b x
    let q := fun x => G.adj a x ∧ Covered G bs x
    have u := unionCard xs.elems p q
    have equal (x : V) : (G.adj a x ∧ Covered G (b::bs) x) ↔ p x ∨ q x := by
      rw [cover_cons]; constructor
      · rintro ⟨ax,bx|bsx⟩
        · exact Or.inl ⟨ax,bx⟩
        · exact Or.inr ⟨ax,bsx⟩
      · rintro (⟨ax,bx⟩|⟨ax,bsx⟩)
        · exact ⟨ax,Or.inl bx⟩
        · exact ⟨ax,Or.inr bsx⟩
    rw [numCongr _ _ _ equal,List.length_cons]
    change num xs.elems p≤1 at pair
    change num xs.elems q≤bs.length at rest
    omega

/-- The union of t neighborhoods loses at most (t choose 2) vertices to overlap. -/
theorem neighborhood_union (G : Graph V) (xs : Enumeration V) (k : Nat)
    (regular : ∀a,num xs.elems (G.adj a)=k) (cs : List V) (distinct : cs.Nodup) :
    2*(cs.length*k) ≤ 2*num xs.elems (Covered G cs)+cs.length*(cs.length-1) := by
  induction cs with
  | nil => simp
  | cons a bs ih =>
    have nd := List.nodup_cons.mp distinct
    have prev := ih nd.2
    have extra := overlap G xs a bs nd.1
    have join := unionCard xs.elems (G.adj a) (Covered G bs)
    rw [regular,← numCongr _ _ _ (cover_cons G a bs)] at join
    have arithmetic : bs.length*(bs.length-1)+2*bs.length=(bs.length+1)*bs.length := by
      cases bs.length with
      | zero => decide
      | succ t => simp only [Nat.succ_sub_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
    simp only [List.length_cons,Nat.add_sub_cancel]
    rw [← arithmetic,Nat.add_mul,Nat.one_mul]
    omega

/-- Every neighbor of a candidate is a zero-codegree exception at the root. -/
theorem far_neighbors (G : Graph V) {u w x : V} (far : Candidate G u w) (wx : G.adj w x) : Defect G u x := by
  refine ⟨fun xu => far.2.1 (G.symm (xu ▸ wx)),?_⟩
  rintro ⟨a,ua,ax⟩; exact far.2.2 ⟨a,x,ua,ax,G.symm wx⟩

/-- The neighborhoods of candidate endpoints all fit inside the root's defect set. -/
theorem far_packing (G : Graph V) (xs : Enumeration V) (k : Nat)
    (regular : ∀a,num xs.elems (G.adj a)=k) {u : V} (cs : List V) (distinct : cs.Nodup)
    (far : ∀w∈cs,Candidate G u w) :
    2*(cs.length*k) ≤ 2*num xs.elems (Defect G u)+cs.length*(cs.length-1) := by
  have bound := neighborhood_union G xs k regular cs distinct
  have incl := mono xs.elems (Covered G cs) (Defect G u) (fun _ ⟨w,hw,wx⟩ => far_neighbors G (far w hw) wx)
  omega

private theorem band_defect {k c n r : Nat} (pos : 0<k)
    (card : (k-1)*(k-1)+k+r=n) (band : n < (k+c+3)^2) :
    r ≤ (2*(c+3)+1)*k+(c+3)*(c+3) := by
  let s := c+3
  have expand : (k+s)^2=k*k+(2*s)*k+s*s := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.two_mul]
    rw [Nat.mul_comm k s];omega
  have first : k*k+1=(k-1)*(k-1)+2*k := by
    cases k with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega
  have up : n<(k+s)^2 := by simpa only [s,Nat.add_assoc] using band
  rw [expand] at up
  change r≤(2*s+1)*k+s*s
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- No list of 2c+8 distinct candidates exists in the missing-order band for sufficiently large k. -/
private theorem forbidden_length (G : Graph V) (xs : Enumeration V) (k c : Nat)
    (regular : ∀a,num xs.elems (G.adj a)=k) {u v : V} (uv : G.adj u v)
    (band : xs.elems.length < (k+c+3)^2)
    (large : (c+3)*(c+3)+(2*c+8)*(2*c+8)<k)
    (cs : List V) (distinct : cs.Nodup) (far : ∀w∈cs,Candidate G u w) : cs.length ≠ 2*c+8 := by
  intro size
  let s := c+3
  let d := 2*s+1
  have eq : 2*c+8=d+1 := by dsimp [d,s]; omega
  have bound := far_packing G xs k regular cs distinct far
  rw [size,eq] at bound
  have maxr := band_defect (c:=c) (by omega : 0<k) (defect_count G xs k regular uv) band
  change num xs.elems (Defect G u) ≤ d*k+s*s at maxr
  have upper : (d+1)*((d+1)-1) ≤ (d+1)*(d+1) := Nat.mul_le_mul_left _ (by omega)
  have prod : (d+1)*k=d*k+k := by simp [Nat.add_mul]
  rw [prod] at bound
  rw [eq] at large
  change s*s+(d+1)*(d+1)<k at large
  omega

/-- In the target band each vertex has at most 2c+7 nonneighbors without a three-edge walk.
This includes vertices at distance two whose nonedge can be added without a quadrilateral. -/
theorem bounded_candidates (G : Graph V) (xs : Enumeration V) (k c : Nat)
    (regular : ∀a,num xs.elems (G.adj a)=k) {u v : V} (uv : G.adj u v)
    (band : xs.elems.length < (k+c+3)^2) (large : (c+3)*(c+3)+(2*c+8)*(2*c+8)<k) :
    num xs.elems (Candidate G u) ≤ 2*c+7 := by
  classical
  let cs := xs.elems.filter (fun x => decide (Candidate G u x))
  have filtered (as : List V) : (as.filter (fun x => decide (Candidate G u x))).length=num as (Candidate G u) := by
    induction as with
    | nil => rfl
    | cons x as ih => by_cases hx : Candidate G u x <;> simp [num,sumOn,hx,ih,num,Nat.add_comm]
  have size : cs.length = num xs.elems (Candidate G u) := filtered _
  apply Classical.byContradiction
  intro h
  have enough : 2*c+8≤cs.length := by omega
  let part := cs.take (2*c+8)
  have nd : cs.Nodup := List.filter_sublist.nodup xs.nodup
  have sub := List.take_sublist (2*c+8) cs
  have good (x : V) (hx : x∈part) : Candidate G u x := of_decide_eq_true (List.mem_filter.mp (sub.subset hx)).2
  have excluded := forbidden_length G xs k c regular uv band large part (sub.nodup nd) good
  exact excluded (by simp only [part,List.length_take,Nat.min_eq_left enough])

#print axioms defect_count
#print axioms neighborhood_union
#print axioms far_neighbors
#print axioms far_packing
#print axioms bounded_candidates

end Ramsey552.FarVertices
