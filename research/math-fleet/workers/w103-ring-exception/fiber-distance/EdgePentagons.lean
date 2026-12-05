import GadgetCardinality

/-! Distinct five-cycles through a fixed edge of a regular graph with no four-cycle. -/
namespace Ramsey552.EdgePentagons
open Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.GadgetCardinality Ramsey552.TerminalCounting

variable {V : Type}

/-- `unique` says that distinct vertices have at most one common neighbor. -/
structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  loopless : ∀ x, ¬ adj x x
  unique : ∀ {u x a b}, u ≠ x → adj u a → adj x a → adj u b → adj x b → a=b

/-- Endpoints of nonbacktracking two-step paths from u whose first edge avoids v. -/
def Front (G : Graph V) (u v x : V) : Prop :=
  x ≠ u ∧ ∃ a, a ≠ v ∧ G.adj u a ∧ G.adj a x

/-- The vertex opposite the edge uv on the cycle u-a-x-b-v-u. -/
def Pentagon (G : Graph V) (u v x : V) : Prop :=
  x ≠ u ∧ x ≠ v ∧ ∃ a b, a ≠ v ∧ b ≠ u ∧ a ≠ b ∧
    G.adj u a ∧ G.adj a x ∧ G.adj v b ∧ G.adj b x

private theorem sumLe (xs : List V) (f g : V → Nat) (h : ∀ x, f x ≤ g x) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem exchange {W : Type} (xs : List V) (ys : List W) (f : V → W → Nat) :
    sumOn xs (fun x => sumOn ys (f x)) = sumOn ys (fun y => sumOn xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sumOn,sumZero]
  | cons x xs ih => simp only [sumOn,GadgetCardinality.sumAdd,ih]

private theorem uniform (xs : List V) (p : V → Prop) (k : Nat) [DecidablePred p] :
    sumOn xs (fun a => if p a then k else 0) = num xs p*k := by
  classical
  induction xs with
  | nil => simp [sumOn,num]
  | cons a xs ih =>
    by_cases h : p a <;> simp [sumOn,num,h,Nat.add_mul, num] at ih ⊢ <;> omega

private theorem singleton (xs : Enumeration V) (p : V → Prop)
    (uniq : ∀ a b, p a → p b → a=b) :
    num xs.elems p = (by classical exact if ∃a,p a then 1 else 0) := by
  classical
  by_cases h : ∃a,p a
  · obtain ⟨a,ha⟩ := h
    have eq (x : V) : (if p x then 1 else 0 : Nat) = if x=a then 1 else 0 := by
      have same : p x ↔ x=a := ⟨fun hx => uniq x a hx ha, fun hx => hx ▸ ha⟩
      simp only [same]
    simp only [num,if_pos (show ∃ x,p x from ⟨a,ha⟩)]
    rw [sumCongr xs.elems _ _ (fun x _ => eq x),marker _ _ _ xs.nodup,if_pos (xs.covers a)]
  · simp only [if_neg h,num]
    calc
      _ = sumOn xs.elems (fun _ => 0) := sumCongr _ _ _ (fun x _ => if_neg (fun hx => h ⟨x,hx⟩))
      _ = _ := sumZero _

private theorem remove_one (xs : Enumeration V) (p : V → Prop) (a : V) (ha : p a) :
    num xs.elems (fun x => x≠a ∧ p x)+1=num xs.elems p := by
  classical
  have mark := marker xs.elems a 1 xs.nodup
  rw [if_pos (xs.covers a)] at mark
  calc
    _ = num xs.elems (fun x => x≠a ∧ p x)+sumOn xs.elems (fun x => if x=a then 1 else 0) := congrArg _ mark.symm
    _ = _ := by
      unfold num
      rw [← GadgetCardinality.sumAdd]
      apply sumCongr;intro x _
      by_cases e : x=a
      · subst x;simp [ha]
      · simp [e]

/-- Two paths with the same other endpoint have the same middle vertex. -/
theorem front_card (G : Graph V) (xs : Enumeration V) (k : Nat)
    (regular : ∀ a, num xs.elems (G.adj a)=k) {u v : V} (uv : G.adj u v) :
    num xs.elems (Front G u v) = (k-1)*(k-1) := by
  classical
  let route := fun (a x : V) => x≠u ∧ a≠v ∧ G.adj u a ∧ G.adj a x
  let indicator := fun a x => @ite Nat (route a x) (Classical.propDecidable _) 1 0
  have byEnd (x : V) : sumOn xs.elems (fun a => indicator a x) = if Front G u v x then 1 else 0 := by
    have h := singleton xs (fun a => route a x) (fun a b ha hb =>
      G.unique (Ne.symm ha.1) ha.2.2.1 (G.symm ha.2.2.2) hb.2.2.1 (G.symm hb.2.2.2))
    have ex : (∃a, route a x) ↔ Front G u v x :=
      ⟨fun ⟨a,ne,ha⟩ => ⟨ne,a,ha⟩, fun ⟨ne,a,ha⟩ => ⟨a,ne,ha⟩⟩
    simpa only [num,indicator,ex] using h
  have byStart (a : V) : sumOn xs.elems (indicator a) = if a≠v ∧ G.adj u a then k-1 else 0 := by
    by_cases h : a≠v ∧ G.adj u a
    · have card := remove_one xs (G.adj a) u (G.symm h.2)
      rw [regular] at card
      change sumOn _ _ = _
      simp only [if_pos h]
      have eq : sumOn xs.elems (indicator a) = num xs.elems (fun x => x≠u ∧ G.adj a x) := by
        unfold num; apply sumCongr; intro x _; simp [indicator,route,h.1,h.2]
      omega
    · simp only [if_neg h]
      calc
        _ = sumOn xs.elems (fun _ => 0) := sumCongr _ _ _ (fun x _ => if_neg (fun hz : route a x => h ⟨hz.2.1,hz.2.2.1⟩))
        _ = _ := sumZero _
  have count := remove_one xs (G.adj u) v uv
  rw [regular] at count
  have equal : num xs.elems (fun a => a≠v ∧ G.adj u a)=k-1 := by omega
  unfold num
  rw [sumCongr xs.elems _ _ (fun x _ => (byEnd x).symm),← exchange xs.elems xs.elems indicator,
    sumCongr xs.elems _ _ (fun a _ => byStart a),uniform,equal]

private def Bad (G : Graph V) (u v x : V) : Prop :=
  x ≠ u ∧ x ≠ v ∧ ∃ a, G.adj u a ∧ G.adj v a ∧ G.adj a x

private theorem bad_bound (G : Graph V) (xs : Enumeration V) (k : Nat)
    (regular : ∀ a, num xs.elems (G.adj a)=k) {u v : V} (uv : G.adj u v) :
    num xs.elems (Bad G u v) ≤ k-2 := by
  classical
  have different : u≠v := fun h => G.loopless v (h ▸ uv)
  by_cases h : ∃ a, G.adj u a ∧ G.adj v a
  · obtain ⟨a,ua,va⟩ := h
    have describe (x : V) : Bad G u v x ↔ x≠v ∧ x≠u ∧ G.adj a x := by
      constructor
      · rintro ⟨xu,xv,b,ub,vb,bx⟩
        have e : b=a := G.unique different ub vb ua va
        exact ⟨xv,xu,e ▸ bx⟩
      · rintro ⟨xv,xu,ax⟩; exact ⟨xu,xv,a,ua,va,ax⟩
    rw [numCongr _ _ _ describe]
    have one := remove_one xs (G.adj a) u (G.symm ua)
    have two := remove_one xs (fun x => x≠u ∧ G.adj a x) v ⟨Ne.symm different,G.symm va⟩
    rw [regular] at one
    omega
  · have empty (x : V) : ¬ Bad G u v x := by
      rintro ⟨_,_,a,ua,va,_⟩; exact h ⟨a,ua,va⟩
    have z : num xs.elems (Bad G u v)=0 := by
      unfold num
      rw [sumCongr xs.elems _ (fun _ => 0) (fun x _ => if_neg (empty x)),sumZero]
    omega

/-- The middle vertex on the u side and its counterpart on the v side are unique. -/
theorem distinct_paths (G : Graph V) {u v x a b a' b' : V}
    (xu : x≠u) (xv : x≠v) (ua : G.adj u a) (ax : G.adj a x)
    (vb : G.adj v b) (bx : G.adj b x) (ua' : G.adj u a') (ax' : G.adj a' x)
    (vb' : G.adj v b') (bx' : G.adj b' x) : a=a' ∧ b=b' :=
  ⟨G.unique (Ne.symm xu) ua (G.symm ax) ua' (G.symm ax'),
   G.unique (Ne.symm xv) vb (G.symm bx) vb' (G.symm bx')⟩

/-- A fixed pair of distinct intermediate neighbors determines at most one opposite vertex. -/
theorem opposite_unique (G : Graph V) {a b x y : V} (ab : a≠b)
    (ax : G.adj a x) (bx : G.adj b x) (ay : G.adj a y) (by' : G.adj b y) : x=y :=
  G.unique ab ax bx ay by'

/-- Every opposite vertex lies outside the union of the endpoints' neighborhoods. -/
theorem opposite_nonadjacent (G : Graph V) {u v x : V} (uv : G.adj u v) (p : Pentagon G u v x) :
    ¬G.adj u x ∧ ¬G.adj v x := by
  obtain ⟨xu,xv,a,b,av,bu,_,ua,ax,vb,bx⟩ := p
  exact ⟨fun ux => bu (G.unique (Ne.symm xv) vb (G.symm bx) (G.symm uv) (G.symm ux)),
    fun vx => av (G.unique (Ne.symm xu) ua (G.symm ax) uv (G.symm vx))⟩

/-- At least 2(k−1)²−N−(k−2) distinct vertices sit opposite each edge on a five-cycle.
The two-path uniqueness makes the opposite vertex identify the entire anchored cycle. -/
theorem many_pentagons (G : Graph V) (xs : Enumeration V) (k : Nat)
    (regular : ∀ a, num xs.elems (G.adj a)=k) {u v : V} (uv : G.adj u v) :
    2*((k-1)*(k-1)) ≤ xs.elems.length + (k-2) + num xs.elems (Pentagon G u v) := by
  classical
  have coverage (x : V) (f : Front G u v x) (g : Front G v u x) :
      Pentagon G u v x ∨ Bad G u v x := by
    obtain ⟨xu,a,av,ua,ax⟩ := f
    obtain ⟨xv,b,bu,vb,bx⟩ := g
    by_cases eq : a=b
    · exact Or.inr ⟨xu,xv,b,eq ▸ ua,vb,bx⟩
    · exact Or.inl ⟨xu,xv,a,b,av,bu,eq,ua,ax,vb,bx⟩
  have point (x : V) : (if Front G u v x then 1 else 0)+(if Front G v u x then 1 else 0) ≤
      1+(if Bad G u v x then 1 else 0)+(if Pentagon G u v x then 1 else 0) := by
    by_cases f : Front G u v x <;> by_cases g : Front G v u x <;>
      by_cases b : Bad G u v x <;> by_cases p : Pentagon G u v x <;>
      simp_all only [if_true,if_false] <;> first | omega | exact False.elim ((coverage x f g).elim p b)
  have total := sumLe xs.elems _ _ point
  simp only [GadgetCardinality.sumAdd,ones] at total
  change num xs.elems (Front G u v)+num xs.elems (Front G v u) ≤
    xs.elems.length+num xs.elems (Bad G u v)+num xs.elems (Pentagon G u v) at total
  rw [front_card G xs k regular uv,front_card G xs k regular (G.symm uv)] at total
  have bound := bad_bound G xs k regular uv
  omega

/-- In the actual open order band, the number of absent pairs of penultimate vertices
is bounded by a constant (depending only on c) times k−1. -/
theorem band_density (G : Graph V) (xs : Enumeration V) (k c : Nat)
    (regular : ∀ a, num xs.elems (G.adj a)=k) {u v : V} (uv : G.adj u v)
    (large : (c+4)^2 ≤ k-1) (band : xs.elems.length < (k+c+3)^2) :
    (k-1)*(k-1) ≤ num xs.elems (Pentagon G u v)+(2*(c+4)+2)*(k-1) := by
  let m := k-1
  let s := c+4
  have positive := remove_one xs (G.adj u) v uv
  rw [regular] at positive
  have shift : k+c+3=m+s := by dsimp [m,s]; omega
  have size : s*s ≤ m := by simpa only [Nat.pow_two] using large
  have expansion : (m+s)^2=m*m+(2*s)*m+s*s := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.two_mul]
    rw [Nat.mul_comm m s]; omega
  rw [shift,expansion] at band
  have count := many_pentagons G xs k regular uv
  change 2*(m*m) ≤ xs.elems.length+(k-2)+num xs.elems (Pentagon G u v) at count
  have slack : k-2≤m := by dsimp [m]; omega
  change m*m ≤ num xs.elems (Pentagon G u v)+(2*s+2)*m
  rw [Nat.add_mul]
  omega

#print axioms opposite_unique
#print axioms distinct_paths
#print axioms opposite_nonadjacent
#print axioms band_density
#print axioms front_card
#print axioms many_pentagons

end Ramsey552.EdgePentagons
