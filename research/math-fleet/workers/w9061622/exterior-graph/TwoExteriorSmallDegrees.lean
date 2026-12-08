module

public import Init

@[expose] public section

namespace Erdos552.HostCubic

variable {V : Type}

def degreeThree (E : V → V → Prop) (v : V) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x, E v x ↔ x = a ∨ x = b ∨ x = c

def wholeLeave (E : V → V → Prop) (core : Fin 4 → V) : Prop :=
  ∀ i v, core i ≠ v → ((¬ ∃ w, E (core i) w ∧ E v w) ↔
    ∃ j : Fin 4, v = core j ∧ i.val % 2 ≠ j.val % 2)

def Injective {A B : Type} (f : A → B) : Prop := ∀ ⦃i j⦄, f i = f j → i = j

def SquareFree (E : V → V → Prop) : Prop :=
  ∀ a b x y, a ≠ b → E a x → E b x → E a y → E b y → x = y

end Erdos552.HostCubic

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

namespace Erdos552.ExteriorGraph

/-- The two parts are the union of p leave squares and its s exterior vertices. -/
abbrev Vertex (p s : Nat) := Sum (Fin (4*p)) (Fin s)

/-- The graph input consists of ordinary simple adjacency, whole leave cycles,
and host degree q+3 with two exterior neighbors for each marked vertex. -/
structure Family (p s q : Nat) where
  adjacent : Vertex p s → Vertex p s → Bool
  symmetric : ∀ u v, adjacent u v = adjacent v u
  loopless : ∀ u, adjacent u u = false
  squareFree : HostCubic.SquareFree (fun u v => adjacent u v = true)
  label : Fin p → Fin 4 → Fin (4*p)
  cover : ∀ u, ∃ i j, label i j = u
  injective : ∀ i, HostCubic.Injective (label i)
  leave : ∀ i, HostCubic.wholeLeave (fun u v => adjacent u v = true) (fun j => Sum.inl (label i j))
  exteriorDegree : ∀ u, finiteSum (fun w : Fin s => (adjacent (.inl u) (.inr w)).toNat) = 2
  degree : ∀ u, finiteSum (fun v : Fin (4*p) => (adjacent (.inl u) (.inl v)).toNat) +
    finiteSum (fun w : Fin s => (adjacent (.inl u) (.inr w)).toNat) = q+3

variable {p s q : Nat}

def coreAdj (F : Family p s q) (u v : Fin (4*p)) := (F.adjacent (.inl u) (.inl v)).toNat
def crossAdj (F : Family p s q) (u : Fin (4*p)) (w : Fin s) := (F.adjacent (.inl u) (.inr w)).toNat
def exteriorAdj (F : Family p s q) (v w : Fin s) := (F.adjacent (.inr v) (.inr w)).toNat

def coreNeighbors (F : Family p s q) (w : Fin s) := finiteSum (fun u => crossAdj F u w)

def exteriorApply (F : Family p s q) (x : Fin s → Nat) (w : Fin s) :=
  finiteSum (fun v => exteriorAdj F w v * x v)

private theorem through_unique {A : Type} [DecidableEq A] (g : A → A → Bool) (symm : ∀ a b, g a b = g b a)
    (square : HostCubic.SquareFree (fun a b => g a b = true)) {u w z : A} (diff : u ≠ w)
    (uz : g u z = true) (wz : g w z = true) (v : A) :
    (g u v).toNat * (g v w).toNat = if v=z then 1 else 0 := by
  by_cases eq : v=z
  · subst v
    simp [uz, symm z w, wz]
  · by_cases h : g u v = true
    · have second : g v w = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        have ew : g w v = true := (symm w v).trans e
        exact eq (square u w v z diff h ew uz wz)
      simp [eq,second]
    · simp [eq,Bool.eq_false_iff.mpr h]

/-- The number of length-two walks between two vertices of the host. -/
def walks (F : Family p s q) (a b : Vertex p s) : Nat :=
  finiteSum (fun v => (F.adjacent a (.inl v)).toNat*(F.adjacent (.inl v) b).toNat) +
  finiteSum (fun v => (F.adjacent a (.inr v)).toNat*(F.adjacent (.inr v) b).toNat)

theorem unique_walk_count (F : Family p s q) {a b : Vertex p s} (diff : a ≠ b)
    (common : ∃ z, F.adjacent a z = true ∧ F.adjacent b z = true) : walks F a b = 1 := by
  obtain ⟨z,az,bz⟩ := common
  have counts := through_unique F.adjacent F.symmetric F.squareFree diff az bz
  have first := sum_congr (fun v : Fin (4*p) => counts (Sum.inl v))
  have second := sum_congr (fun v : Fin s => counts (Sum.inr v))
  unfold walks
  rw [first,second]
  cases z with
  | inl k => simp [sum_delta,sum_const]
  | inr k => simp [sum_delta,sum_const]

/-- Entrywise form of CB+BE=J. The unique common neighbor is derived from
C4-freeness and the original whole-leave-component hypothesis. -/
theorem cross_block_identity (F : Family p s q) (u : Fin (4*p)) (w : Fin s) :
    finiteSum (fun v => coreAdj F u v * crossAdj F v w) +
    finiteSum (fun v => crossAdj F u v * exteriorAdj F v w) = 1 := by
  classical
  obtain ⟨i,j,rfl⟩ := F.cover u
  let a : Vertex p s := .inl (F.label i j)
  let b : Vertex p s := .inr w
  have diff : a ≠ b := by intro h; dsimp [a,b] at h; cases h
  apply unique_walk_count F diff
  apply Classical.byContradiction
  intro no
  obtain ⟨k,e,_⟩ := (F.leave i j b diff).mp no
  dsimp [b] at e
  cases e

theorem core_degree (F : Family p s q) (u : Fin (4*p)) : finiteSum (coreAdj F u) = q+1 := by
  have total := F.degree u
  rw [F.exteriorDegree u] at total
  change finiteSum (coreAdj F u) + 2 = q+3 at total
  omega

/-- Column form Ek+(q+1)k=4p·1. Here k(w) counts the host neighbors of
exterior vertex w lying in the selected union of squares. -/
theorem exterior_neighbor_equation (F : Family p s q) (w : Fin s) :
    (q+1)*coreNeighbors F w + exteriorApply F (coreNeighbors F) w = 4*p := by
  have summed := sum_congr (fun u : Fin (4*p) => cross_block_identity F u w)
  rw [sum_add,sum_const,Nat.mul_one] at summed
  have first : finiteSum (fun u => finiteSum (fun v => coreAdj F u v * crossAdj F v w)) =
        (q+1)*coreNeighbors F w := by
    rw [sum_swap]
    calc _ = finiteSum (fun v => (q+1)*crossAdj F v w) := by
           apply sum_congr
           intro v
           calc _ = finiteSum (fun u => crossAdj F v w * coreAdj F v u) := by
                  apply sum_congr
                  intro u
                  have eq : coreAdj F u v = coreAdj F v u := congrArg Bool.toNat (F.symmetric (.inl u) (.inl v))
                  rw [eq,Nat.mul_comm]
                _ = (q+1)*crossAdj F v w := by rw [sum_scale,core_degree,Nat.mul_comm]
         _ = _ := sum_scale (q+1) _
  have second : finiteSum (fun u => finiteSum (fun v => crossAdj F u v * exteriorAdj F v w)) =
        exteriorApply F (coreNeighbors F) w := by
    rw [sum_swap]
    apply sum_congr
    intro v
    calc _ = finiteSum (fun u => exteriorAdj F w v * crossAdj F u v) := by
           apply sum_congr
           intro u
           have eq : exteriorAdj F v w = exteriorAdj F w v := congrArg Bool.toNat (F.symmetric (.inr v) (.inr w))
           rw [eq,Nat.mul_comm]
         _ = _ := sum_scale _ _
  rwa [first,second] at summed

/-- The bound on each exterior core degree is an ordinary integer quotient. -/
theorem exterior_degree_cap (F : Family p s q) (w : Fin s) : coreNeighbors F w ≤ (4*p)/(q+1) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.mul_comm]
  have h := exterior_neighbor_equation F w
  omega

/-- Double-counting the two external edges at every selected vertex. -/
theorem total_core_neighbors (F : Family p s q) : finiteSum (coreNeighbors F) = 8*p := by
  change finiteSum (fun w => finiteSum (fun u => crossAdj F u w)) = 8*p
  rw [sum_swap]
  have eq := sum_congr (fun u : Fin (4*p) => F.exteriorDegree u)
  change finiteSum (fun u => finiteSum (crossAdj F u)) = finiteSum (fun _ : Fin (4*p) => 2) at eq
  rw [eq,sum_const]
  omega

/-- Double-counted quadratic exterior energy, without any spectral hypothesis. -/
theorem neighbor_energy (F : Family p s q) :
    finiteSum (fun w => coreNeighbors F w * exteriorApply F (coreNeighbors F) w) +
      (q+1)*finiteSum (fun w => (coreNeighbors F w)^2) = 32*p^2 := by
  have entry (w : Fin s) : coreNeighbors F w * exteriorApply F (coreNeighbors F) w +
      (q+1)*(coreNeighbors F w)^2 = (4*p)*coreNeighbors F w := by
    have eq := exterior_neighbor_equation F w
    have scale := congrArg (fun x => x*coreNeighbors F w) eq
    grind only
  have total := sum_congr entry
  rw [sum_add,sum_scale,sum_scale,total_core_neighbors] at total
  have right : (4*p)*(8*p) = 32*p^2 := by grind only
  rwa [right] at total

end Erdos552.ExteriorGraph

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem no_walk_count (F : Family p s q) {a b : Vertex p s}
    (no : ¬ ∃ z, F.adjacent a z = true ∧ F.adjacent b z = true) : walks F a b = 0 := by
  have zero (v : Vertex p s) : (F.adjacent a v).toNat*(F.adjacent v b).toNat = 0 := by
    by_cases av : F.adjacent a v = true
    · have vb : F.adjacent v b = false := Bool.eq_false_iff.mpr (fun e => no ⟨v,av,(F.symmetric b v).trans e⟩)
      simp [vb]
    · simp [Bool.eq_false_iff.mpr av]
  unfold walks
  rw [sum_congr (fun i => zero (.inl i)),sum_congr (fun x => zero (.inr x)),sum_const,sum_const]
  omega

private theorem diagonal_walks (F : Family p s q) (i : Fin (4*p)) : walks F (.inl i) (.inl i) = q+3 := by
  have back (v : Vertex p s) : (F.adjacent (.inl i) v).toNat*(F.adjacent v (.inl i)).toNat =
      (F.adjacent (.inl i) v).toNat := by
    rw [F.symmetric v (.inl i)]
    cases F.adjacent (.inl i) v <;> decide
  unfold walks
  rw [sum_congr (fun j => back (.inl j)),sum_congr (fun x => back (.inr x))]
  exact F.degree i

private def leftNeighbor (j : Fin 4) : Fin 4 := if j.val%2=0 then 1 else 0
private def rightNeighbor (j : Fin 4) : Fin 4 := if j.val%2=0 then 3 else 2
private theorem square_labels : ∀ j : Fin 4,
    leftNeighbor j ≠ j ∧ rightNeighbor j ≠ j ∧ leftNeighbor j ≠ rightNeighbor j ∧
      ∀ k : Fin 4, (j.val%2 ≠ k.val%2 ↔ k=leftNeighbor j ∨ k=rightNeighbor j) := by decide

private theorem weighted_delta {n : Nat} (a : Fin n) (k : Nat) :
    finiteSum (fun v => if v=a then k else 0) = k := by
  calc _ = finiteSum (fun v => k*(if v=a then 1 else 0)) := by
         apply sum_congr
         intro v
         by_cases e : v=a <;> simp [e]
       _ = k := by rw [sum_scale,sum_delta,Nat.mul_one]

/-- Sum of the entire row of the host square over its core endpoints.
The actual leave has exactly two missing off-diagonal walks in this row. -/
theorem core_walk_row (F : Family p s q) (u : Fin (4*p)) :
    finiteSum (fun v : Fin (4*p) => walks F (.inl u) (.inl v)) = 4*p+q := by
  classical
  obtain ⟨i,j,cover⟩ := F.cover u
  let l := F.label i (leftNeighbor j)
  let r := F.label i (rightNeighbor j)
  have sl := square_labels j
  have lu : l ≠ u := fun e => sl.1 (F.injective i (e.trans cover.symm))
  have ru : r ≠ u := fun e => sl.2.1 (F.injective i (e.trans cover.symm))
  have lr : l ≠ r := fun e => sl.2.2.1 (F.injective i e)
  have zero (v : Fin (4*p)) (ne : v ≠ u) :
      (¬ ∃ z, F.adjacent (.inl u) z = true ∧ F.adjacent (.inl v) z = true) ↔ v=l ∨ v=r := by
    have neq : (Sum.inl (F.label i j) : Vertex p s) ≠ .inl v := by
      intro eq
      exact ne ((Sum.inl.inj eq).symm.trans cover)
    have closure := F.leave i j (.inl v) neq
    change (¬∃ z, F.adjacent (.inl (F.label i j)) z = true ∧ F.adjacent (.inl v) z = true) ↔
      ∃ k : Fin 4, (Sum.inl v : Vertex p s) = .inl (F.label i k) ∧ j.val%2 ≠ k.val%2 at closure
    rw [cover] at closure
    rw [closure]
    constructor
    · rintro ⟨k,e,h⟩
      rcases (sl.2.2.2 k).mp h with rfl | rfl
      · exact Or.inl (Sum.inl.inj e)
      · exact Or.inr (Sum.inl.inj e)
    · rintro (rfl | rfl)
      · exact ⟨leftNeighbor j,rfl,(sl.2.2.2 _).mpr (Or.inl rfl)⟩
      · exact ⟨rightNeighbor j,rfl,(sl.2.2.2 _).mpr (Or.inr rfl)⟩
  have count (v : Fin (4*p)) : walks F (.inl u) (.inl v) + (if v=l then 1 else 0) +
      (if v=r then 1 else 0) = 1+(if v=u then q+2 else 0) := by
    by_cases vu : v=u
    · subst v
      simp [diagonal_walks,Ne.symm lu,Ne.symm ru]; omega
    by_cases vl : v=l
    · subst v
      have z := no_walk_count F ((zero l vu).mpr (Or.inl rfl))
      simp [z,lr,vu]
    by_cases vr : v=r
    · subst v
      have z := no_walk_count F ((zero r vu).mpr (Or.inr rfl))
      simp [z,vl,vu]
    have common : ∃ z, F.adjacent (.inl u) z=true ∧ F.adjacent (.inl v) z=true := by
      apply Classical.byContradiction
      intro no
      rcases (zero v vu).mp no with e | e
      · exact vl e
      · exact vr e
    have neq : (Sum.inl u : Vertex p s) ≠ .inl v := fun e => vu (Sum.inl.inj e).symm
    simp [unique_walk_count F neq common,vl,vr,vu]
  have total := sum_congr count
  rw [sum_add,sum_add,sum_add,sum_delta,sum_delta,sum_const,weighted_delta] at total
  omega

/-- The core–exterior incidence times the exterior degree vector is the
constant 4p−(q²+q+1), proved by counting walks in the actual host. -/
theorem core_times_exterior_degree (F : Family p s q) (u : Fin (4*p)) :
    finiteSum (fun w => crossAdj F u w * coreNeighbors F w) + (q*q+q+1) = 4*p := by
  have counts := core_walk_row F u
  change finiteSum (fun v => finiteSum (fun z => coreAdj F u z * coreAdj F z v) +
    finiteSum (fun z => crossAdj F u z * (F.adjacent (.inr z) (.inl v)).toNat)) = 4*p+q at counts
  rw [sum_add,sum_swap] at counts
  have inside : finiteSum (fun z => finiteSum (fun v => coreAdj F u z * coreAdj F z v)) = (q+1)^2 := by
    calc _ = finiteSum (fun z => (q+1)*coreAdj F u z) := by
           apply sum_congr
           intro z
           rw [sum_scale,core_degree,Nat.mul_comm]
         _ = _ := by rw [sum_scale,core_degree]; grind only
  have outside : finiteSum (fun v => finiteSum (fun z => crossAdj F u z * (F.adjacent (.inr z) (.inl v)).toNat)) =
      finiteSum (fun z => crossAdj F u z * coreNeighbors F z) := by
    rw [sum_swap]
    apply sum_congr
    intro z
    calc _ = finiteSum (fun v => crossAdj F u z * crossAdj F v z) := by
           apply sum_congr
           intro v
           rw [F.symmetric (.inr z) (.inl v)]; rfl
         _ = _ := sum_scale _ _
  rw [inside,outside] at counts
  have id : (q+1)^2 = q*q+2*q+1 := by grind only
  omega

/-- Entrywise Bk = λ·1 with λ = 4p−q²−q−1. -/
theorem incidence_times_degree (F : Family p s q) (u : Fin (4*p)) :
    finiteSum (fun w => crossAdj F u w * coreNeighbors F w) = 4*p-(q*q+q+1) := by
  have eq := core_times_exterior_degree F u
  omega

/-- Squared norm of the exterior core degree vector. -/
theorem exterior_degree_norm (F : Family p s q) :
    finiteSum (fun w => (coreNeighbors F w)^2) = (4*p)*(4*p-(q*q+q+1)) := by
  have total := sum_congr (incidence_times_degree F)
  rw [sum_swap,sum_const] at total
  have eq (w : Fin s) : finiteSum (fun u => crossAdj F u w * coreNeighbors F w) = (coreNeighbors F w)^2 := by
    calc _ = finiteSum (fun u => coreNeighbors F w * crossAdj F u w) := sum_congr (fun _ => Nat.mul_comm ..)
         _ = _ := by rw [sum_scale]; change coreNeighbors F w * coreNeighbors F w = _; grind only
  rwa [sum_congr eq] at total

/-- The full transferred quadratic form ⟨k,Ek⟩ is determined by p and q. -/
theorem exterior_quadratic_form (F : Family p s q) :
    finiteSum (fun w => coreNeighbors F w * exteriorApply F (coreNeighbors F) w) +
      (q+1)*(4*p)*(4*p-(q*q+q+1)) = 32*p^2 := by
  have h := neighbor_energy F
  rw [exterior_degree_norm] at h
  simpa only [Nat.mul_assoc] using h

end Erdos552.ExteriorGraph

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem sum_filtered {A : Type} (l : List A) (flag : A → Bool) (weight : A → Nat) :
    onList (fun x => (flag x).toNat*weight x) l = onList weight (l.filter flag) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : flag a <;> simp [onList,h,ih]

private theorem count_filtered {A : Type} (l : List A) (flag : A → Bool) :
    onList (fun x => (flag x).toNat) l = (l.filter flag).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : flag a <;> simp [onList,h,ih,Nat.add_comm]

private theorem two_list {A : Type} (l : List A) (len : l.length=2) : ∃ x y, l=[x,y] := by
  cases l with
  | nil => simp at len
  | cons x l =>
    cases l with
    | nil => simp at len
    | cons y l =>
      have empty : l=[] := List.length_eq_zero_iff.mp (by simpa using len)
      exact ⟨x,y,by rw [empty]⟩

/-- The unordered pair of exterior neighbors has distinct endpoints and a
fixed endpoint-degree sum for every core vertex of the actual host. -/
theorem core_gives_pair (F : Family p s q) (u : Fin (4*p)) :
    ∃ x y : Fin s, x ≠ y ∧ (∀ w, F.adjacent (.inl u) (.inr w) = true ↔ w=x ∨ w=y) ∧
      coreNeighbors F x+coreNeighbors F y = 4*p-(q*q+q+1) := by
  let ns := (List.finRange s).filter (fun w => F.adjacent (.inl u) (.inr w))
  have len : ns.length=2 := (count_filtered (List.finRange s) (fun w => F.adjacent (.inl u) (.inr w))).symm.trans (F.exteriorDegree u)
  obtain ⟨x,y,e⟩ := two_list ns len
  have nodup : ns.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  rw [e] at nodup
  have xy : x ≠ y := by simpa using nodup
  have spec (w : Fin s) : F.adjacent (.inl u) (.inr w)=true ↔ w=x ∨ w=y := by
    have mem : w ∈ ns ↔ F.adjacent (.inl u) (.inr w)=true := by simp [ns]
    rw [e] at mem
    simpa using mem.symm
  have sum := sum_filtered (List.finRange s) (fun w => F.adjacent (.inl u) (.inr w)) (coreNeighbors F)
  change finiteSum (fun w => crossAdj F u w * coreNeighbors F w) = onList (coreNeighbors F) ns at sum
  rw [e,incidence_times_degree] at sum
  exact ⟨x,y,xy,spec,by simpa [onList] using sum.symm⟩

/-- The auxiliary simple graph on exterior vertices joins the endpoints
of each core vertex's exterior pair. -/
def PairAdjacent (F : Family p s q) (x y : Fin s) : Prop :=
  x ≠ y ∧ ∃ u : Fin (4*p), F.adjacent (.inl u) (.inr x)=true ∧ F.adjacent (.inl u) (.inr y)=true

/-- A given unordered exterior pair is contributed by at most one core
vertex of the host. -/
theorem pair_unique_core (F : Family p s q) (x y : Fin s) (neq : x ≠ y) (a b : Fin (4*p))
    (ax : F.adjacent (.inl a) (.inr x)=true) (ay : F.adjacent (.inl a) (.inr y)=true)
    (bx : F.adjacent (.inl b) (.inr x)=true) (by' : F.adjacent (.inl b) (.inr y)=true) : a=b := by
  have diff : (Sum.inr x : Vertex p s) ≠ .inr y := fun h => neq (Sum.inr.inj h)
  apply Sum.inl.inj (α:=Fin (4*p)) (β:=Fin s)
  exact F.squareFree (.inr x) (.inr y) (.inl a) (.inl b) diff
    ((F.symmetric _ _).trans ax) ((F.symmetric _ _).trans ay)
    ((F.symmetric _ _).trans bx) ((F.symmetric _ _).trans by')

theorem pair_weight (F : Family p s q) {x y : Fin s} (adj : PairAdjacent F x y) :
    coreNeighbors F x+coreNeighbors F y = 4*p-(q*q+q+1) := by
  obtain ⟨ne,u,ux,uy⟩ := adj
  obtain ⟨a,b,ab,spec,weight⟩ := core_gives_pair F u
  rcases (spec x).mp ux with e | e <;> rcases (spec y).mp uy with e' | e' <;> grind only

end Erdos552.ExteriorGraph

namespace Erdos552.ExteriorGraph

private theorem list_mono {A : Type} (l : List A) {f g : A → Nat} (h : ∀ a, f a ≤ g a) :
    onList f l ≤ onList g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a) ih

private theorem sum_mono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finiteSum f ≤ finiteSum g := list_mono _ h

private theorem list_term {A : Type} (l : List A) (f : A → Nat) (a : A) (ha : a ∈ l) :
    f a ≤ onList f l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.mem_cons] at ha
    rcases ha with rfl | h
    · simp [onList]
    · have := ih h; change f a ≤ f b + onList f l; omega

private theorem term_le {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ finiteSum f :=
  list_term _ f i (List.mem_finRange i)

variable {p s q : Nat}

def weightGroup (F : Family p s q) (t : Nat) (v : Fin s) :=
  if coreNeighbors F v = t then 1 else 0

def groupNeighbors (F : Family p s q) (t : Nat) (v : Fin s) :=
  finiteSum (fun u => exteriorAdj F v u * weightGroup F t u)

private theorem split_weights (F : Family 3 s 2) (a b : Nat) (ha : 0<a) (hb : a<b)
    (kind : ∀ v, coreNeighbors F v=0 ∨ coreNeighbors F v=a ∨ coreNeighbors F v=b) (w : Fin s) :
    3*coreNeighbors F w + a*groupNeighbors F a w + b*groupNeighbors F b w = 12 := by
  have eq := exterior_neighbor_equation F w
  have entry (z : Fin s) : exteriorAdj F w z * coreNeighbors F z =
      a*(exteriorAdj F w z * weightGroup F a z)+b*(exteriorAdj F w z * weightGroup F b z) := by
    rcases kind z with h|h|h
    · simp [weightGroup,h, Nat.ne_of_lt ha, show (0:Nat) ≠ b by omega]
    · simp [weightGroup,h,Nat.ne_of_lt hb,Nat.mul_comm]
    · simp [weightGroup,h,Nat.ne_of_gt hb,Nat.mul_comm]
  have rows := sum_congr entry
  rw [sum_add,sum_scale,sum_scale] at rows
  change exteriorApply F (coreNeighbors F) w =
    a*groupNeighbors F a w + b*groupNeighbors F b w at rows
  rw [rows] at eq
  omega

private theorem reverse_empty (F : Family p s q) (a b : Nat)
    (no : ∀ v, coreNeighbors F v=b → groupNeighbors F a v=0)
    (w : Fin s) (hw : coreNeighbors F w=a) : groupNeighbors F b w=0 := by
  have eq (v : Fin s) : exteriorAdj F w v * weightGroup F b v = 0 := by
    by_cases h : coreNeighbors F v=b
    · have le := term_le (fun u => exteriorAdj F v u * weightGroup F a u) w
      change _ ≤ groupNeighbors F a v at le
      rw [no v h] at le
      have rev : exteriorAdj F w v = exteriorAdj F v w := congrArg Bool.toNat (F.symmetric (.inr w) (.inr v))
      simp [weightGroup,hw] at le
      simp [weightGroup,h,rev,le]
    · simp [weightGroup,h]
  change finiteSum _ = 0
  rw [sum_congr eq,sum_const,Nat.mul_zero]

private def markedAdj (F : Family p s q) (t : Nat) (u v : Fin s) :=
  if coreNeighbors F u=t ∧ coreNeighbors F v=t then F.adjacent (.inr u) (.inr v) else false

private theorem marked_symm (F : Family p s q) (t : Nat) (u v : Fin s) :
    markedAdj F t u v=markedAdj F t v u := by
  by_cases h : coreNeighbors F u=t ∧ coreNeighbors F v=t
  · simp only [markedAdj,if_pos h,if_pos (And.intro h.2 h.1)]
    exact F.symmetric _ _
  · have rev : ¬ (coreNeighbors F v=t ∧ coreNeighbors F u=t) := fun z => h ⟨z.2,z.1⟩
    simp only [markedAdj,if_neg h,if_neg rev]

private theorem marked_true (F : Family p s q) {t : Nat} {u v : Fin s}
    (h : markedAdj F t u v=true) :
    coreNeighbors F u=t ∧ coreNeighbors F v=t ∧ F.adjacent (.inr u) (.inr v)=true := by
  unfold markedAdj at h
  split at h <;> simp_all

private theorem marked_degree (F : Family p s q) (t d : Nat)
    (reg : ∀ u, coreNeighbors F u=t → groupNeighbors F t u=d) (u : Fin s) :
    finiteSum (fun v => (markedAdj F t u v).toNat) = d*weightGroup F t u := by
  by_cases h : coreNeighbors F u=t
  · have entry (v : Fin s) : (markedAdj F t u v).toNat = exteriorAdj F u v * weightGroup F t v := by
      by_cases hv : coreNeighbors F v=t <;> simp [markedAdj,exteriorAdj,weightGroup,h,hv]
    rw [sum_congr entry]
    change groupNeighbors F t u = _
    simp [reg u h,weightGroup,h]
  · simp [markedAdj,h,weightGroup,sum_const]

/-- A two-walk count inside a positive size, regular weight class of the exterior graph. -/
theorem regular_weight_count (F : Family p s q) (t d : Nat)
    (reg : ∀ u, coreNeighbors F u=t → groupNeighbors F t u=d)
    (w : Fin s) (hw : coreNeighbors F w=t) :
    d*d+1 ≤ finiteSum (weightGroup F t)+d := by
  let g := markedAdj F t
  let walk (u v : Fin s) := finiteSum (fun z => (g u z).toNat*(g z v).toNat)
  have sym (u v : Fin s) : g u v=g v u := marked_symm F t u v
  have sf : HostCubic.SquareFree (fun u v => g u v=true) := by
    intro u v x y ne ux vx uy vy
    have h := F.squareFree (.inr u) (.inr v) (.inr x) (.inr y) (by simpa using ne)
      (marked_true F ux).2.2 (marked_true F vx).2.2 (marked_true F uy).2.2 (marked_true F vy).2.2
    exact Sum.inr.inj h
  have weight_one : weightGroup F t w=1 := by simp [weightGroup,hw]
  have dw : finiteSum (fun z => (g w z).toNat)=d := by simpa [weight_one] using marked_degree F t d reg w
  have localBound (v : Fin s) : walk w v + (if v=w then 1 else 0) ≤
      weightGroup F t v + d*(if v=w then 1 else 0) := by
    by_cases h : v=w
    · subst v
      have entry (z : Fin s) : (g w z).toNat*(g z w).toNat=(g w z).toNat := by
        rw [sym z w]; cases g w z <;> decide
      have id : walk w w=d := (sum_congr entry).trans dw
      simp [id,weight_one,Nat.add_comm]
    · by_cases hc : ∃ z, g w z=true ∧ g v z=true
      · obtain ⟨z,uz,vz⟩ := hc
        have eq := sum_congr (through_unique g sym sf (Ne.symm h) uz vz)
        have one : walk w v=1 := eq.trans (sum_delta z)
        have hv := (marked_true F vz).1
        simp [one,h,weightGroup,hv]
      · have term (z : Fin s) : (g w z).toNat*(g z v).toNat = 0 := by
          rw [sym z v]
          by_cases hz : g w z=true
          · have hv : g v z=false := Bool.eq_false_iff.mpr (fun e => hc ⟨z,hz,e⟩)
            simp [hv]
          · simp [Bool.eq_false_iff.mpr hz]
        have hzero : walk w v=0 := by change finiteSum _=0; rw [sum_congr term,sum_const,Nat.mul_zero]
        simp [h,hzero]
  have upper := sum_mono localBound
  rw [sum_add,sum_add,sum_scale,sum_delta,Nat.mul_one] at upper
  have total : finiteSum (walk w) = d*d := by
    change finiteSum (fun v => finiteSum (fun z => (g w z).toNat*(g z v).toNat)) = _
    rw [sum_swap]
    have point (z : Fin s) : finiteSum (fun v => (g w z).toNat*(g z v).toNat) = d*(g w z).toNat := by
      rw [sum_scale,marked_degree F t d reg z]
      by_cases hz : g w z=true
      · have h := (marked_true F hz).2.1
        simp [hz,weightGroup,h]
      · simp [Bool.eq_false_iff.mpr hz]
    rw [sum_congr point,sum_scale,dw]
  rwa [total] at upper

private theorem class_nonempty (F : Family p s q) (t : Nat) (h : 0<finiteSum (weightGroup F t)) :
    ∃ w, coreNeighbors F w=t := by
  apply Classical.byContradiction
  intro hn
  have eq (w : Fin s) : weightGroup F t w=0 := by
    simp [weightGroup,show coreNeighbors F w ≠ t by intro e; exact hn ⟨w,e⟩]
  rw [sum_congr eq,sum_const,Nat.mul_zero] at h
  omega

/-- Neither exterior weight distribution of the triangular quotient can occur in a C4-free host. -/
theorem triangle_distributions_impossible (F : Family 3 s 2)
    (classes :
      ((∀ v, coreNeighbors F v=0 ∨ coreNeighbors F v=1 ∨ coreNeighbors F v=4) ∧
       finiteSum (weightGroup F 1)=12) ∨
      ((∀ v, coreNeighbors F v=0 ∨ coreNeighbors F v=2 ∨ coreNeighbors F v=3) ∧
       finiteSum (weightGroup F 2)=6)) : False := by
  rcases classes with ⟨kind,count⟩|⟨kind,count⟩
  · have rel := split_weights F 1 4 (by decide) (by decide) kind
    have zero (u : Fin s) (h : coreNeighbors F u=4) : groupNeighbors F 1 u=0 := by
      have := rel u; omega
    have reg (u : Fin s) (h : coreNeighbors F u=1) : groupNeighbors F 1 u=9 := by
      have := reverse_empty F 1 4 zero u h; have := rel u; omega
    obtain ⟨w,hw⟩ := class_nonempty F 1 (by omega)
    have := regular_weight_count F 1 9 reg w hw
    omega
  · have rel := split_weights F 2 3 (by decide) (by decide) kind
    have zero (u : Fin s) (h : coreNeighbors F u=3) : groupNeighbors F 2 u=0 := by
      have := rel u; omega
    have reg (u : Fin s) (h : coreNeighbors F u=2) : groupNeighbors F 2 u=3 := by
      have := reverse_empty F 2 3 zero u h; have := rel u; omega
    obtain ⟨w,hw⟩ := class_nonempty F 2 (by omega)
    have := regular_weight_count F 2 3 reg w hw
    omega

end Erdos552.ExteriorGraph

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem term_bound {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ finiteSum f := by
  have entry (l : List (Fin n)) (mem : i ∈ l) : f i ≤ onList f l := by
    induction l with
    | nil => simp at mem
    | cons a l ih =>
      rcases List.mem_cons.mp mem with rfl | h
      · simp [onList]
      · have le := ih h
        change f i ≤ f a + onList f l
        omega
  exact entry _ (List.mem_finRange i)

private theorem positive_at_edge (F : Family p s q) {u : Fin (4*p)} {v : Fin s}
    (edge : F.adjacent (.inl u) (.inr v)=true) : 0 < coreNeighbors F v := by
  have hi := term_bound (fun a => crossAdj F a v) u
  change crossAdj F u v ≤ coreNeighbors F v at hi
  have first : crossAdj F u v=1 := by simp [crossAdj,edge]
  omega

private theorem weighted_single {n : Nat} (w : Fin n) (k : Nat) :
    finiteSum (fun v => if v=w then k else 0) = k := by
  calc _ = finiteSum (fun v => k*(if v=w then 1 else 0)) := by
         apply sum_congr
         intro v
         by_cases h : v=w <;> simp [h]
       _ = k := by rw [sum_scale,sum_delta,Nat.mul_one]

/-- An arbitrary weighted incidence row is the sum of its two endpoint weights. -/
private theorem endpoints (F : Family p s q) {u : Fin (4*p)} {x y : Fin s}
    (xy : x ≠ y) (row : ∀ v, F.adjacent (.inl u) (.inr v)=true ↔ v=x ∨ v=y)
    (weight : Fin s → Nat) : finiteSum (fun v => crossAdj F u v * weight v) = weight x+weight y := by
  have term (v : Fin s) : crossAdj F u v * weight v =
      (if v=x then weight x else 0) + (if v=y then weight y else 0) := by
    by_cases vx : v=x
    · subst v
      have ed := (row x).mpr (Or.inl rfl)
      simp [crossAdj,ed,xy]
    by_cases vy : v=y
    · subst v
      have ed := (row y).mpr (Or.inr rfl)
      simp [crossAdj,ed,vx]
    have missing : F.adjacent (.inl u) (.inr v)=false := Bool.eq_false_iff.mpr (fun h => ((row v).mp h).elim vx vy)
    simp [crossAdj,missing,vx,vy]
  rw [sum_congr term,sum_add,weighted_single,weighted_single]

private theorem class_mass (F : Family p s q) (i : Nat) :
    finiteSum (fun u => finiteSum (fun v => crossAdj F u v * weightGroup F i v)) =
    i*finiteSum (weightGroup F i) := by
  rw [sum_swap]
  calc _ = finiteSum (fun v => i*weightGroup F i v) := by
         apply sum_congr
         intro v
         calc _ = finiteSum (fun u => weightGroup F i v * crossAdj F u v) := sum_congr (fun _ => Nat.mul_comm ..)
              _ = weightGroup F i v * coreNeighbors F v := sum_scale _ _
              _ = _ := by by_cases eq : coreNeighbors F v=i <;> simp [weightGroup,eq]
       _ = _ := sum_scale _ _

/-- The two endpoint-degree classes complementary to λ contribute equally
many incidences. This follows edge by edge in the actual auxiliary graph. -/
theorem class_paired (F : Family p s q) (i : Nat) (_pos : 0<i) (lt : i<4*p-(q*q+q+1)) :
    i*finiteSum (weightGroup F i) = (4*p-(q*q+q+1)-i)*finiteSum (weightGroup F (4*p-(q*q+q+1)-i)) := by
  let l := 4*p-(q*q+q+1)
  rw [← class_mass,← class_mass]
  apply sum_congr
  intro u
  obtain ⟨x,y,xy,edge,degree⟩ := core_gives_pair F u
  rw [endpoints F xy edge,endpoints F xy edge]
  change weightGroup F i x+weightGroup F i y = weightGroup F (l-i) x+weightGroup F (l-i) y
  change coreNeighbors F x+coreNeighbors F y=l at degree
  have a : coreNeighbors F x=i ↔ coreNeighbors F y=l-i := by omega
  have b : coreNeighbors F y=i ↔ coreNeighbors F x=l-i := by omega
  unfold weightGroup
  simp only [← a,← b]
  exact Nat.add_comm ..

private theorem has_core_neighbor (F : Family p s q) (v : Fin s) (pos : 0<coreNeighbors F v) :
    ∃ u : Fin (4*p), F.adjacent (.inl u) (.inr v) = true := by
  apply Classical.byContradiction
  intro none
  have term (u : Fin (4*p)) : crossAdj F u v=0 := by
    have absent := Bool.eq_false_iff.mpr (fun e => none ⟨u,e⟩)
    simp [crossAdj,absent]
  have z := sum_congr term
  rw [sum_const,Nat.mul_zero] at z
  change coreNeighbors F v=0 at z
  omega

/-- Positive exterior weights are strictly less than the endpoint sum λ. -/
theorem positive_weight_below_sum (F : Family p s q) (v : Fin s) (pos : 0<coreNeighbors F v) :
    coreNeighbors F v < 4*p-(q*q+q+1) := by
  obtain ⟨u,edge⟩ := has_core_neighbor F v pos
  obtain ⟨x,y,_,spec,weight⟩ := core_gives_pair F u
  have xp := positive_at_edge F ((spec x).mpr (Or.inl rfl))
  have yp := positive_at_edge F ((spec y).mpr (Or.inr rfl))
  rcases (spec v).mp edge with e | e <;> rw [e] <;> omega

theorem class_inactive (F : Family p s q) (i : Nat) (pos : 0<i)
    (bad : 4*p/(q+1)<i ∨ 4*p-(q*q+q+1)≤i) : finiteSum (weightGroup F i)=0 := by
  have term (v : Fin s) : weightGroup F i v=0 := by
    have ne : coreNeighbors F v≠i := by
      intro eq
      have cap := exterior_degree_cap F v
      have strictly := positive_weight_below_sum F v (by omega)
      omega
    simp [weightGroup,ne]
  rw [sum_congr term,sum_const,Nat.mul_zero]

/-- Positivity of the principal quantity and the exterior diagonal bound
are consequences of adjacency on any nonempty family. -/
theorem principal_positive (F : Family p s q) (hp : 0<p) : q*q+q+1<4*p := by
  let u : Fin (4*p) := ⟨0,by omega⟩
  obtain ⟨x,y,_,edge,weight⟩ := core_gives_pair F u
  have pos := positive_at_edge F ((edge x).mpr (Or.inl rfl))
  omega

theorem principal_diagonal_bound (F : Family p s q) (hp : 0<p) :
    (q+1)*(4*p-(q*q+q+1)) ≤ 8*p := by
  apply Nat.le_of_mul_le_mul_left (c:=4*p) _ (by omega)
  have energy := exterior_quadratic_form F
  have regroup : 4*p*((q+1)*(4*p-(q*q+q+1))) = (q+1)*(4*p)*(4*p-(q*q+q+1)) := by grind only
  have right : (4*p)*(8*p)=32*p^2 := by grind only
  omega

end Erdos552.ExteriorGraph

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- The degree weights at both endpoints of any core edge are positive, and
the pointwise exterior-neighbor equation bounds each by the same integer. -/
theorem endpoint_sum_bounds (F : Family p s q) (hp : 0<p) :
    2 ≤ 4*p-(q*q+q+1) ∧ 4*p-(q*q+q+1) ≤ 2*((4*p)/(q+1)) := by
  let u : Fin (4*p) := ⟨0,by omega⟩
  obtain ⟨x,y,_,row,weight⟩ := core_gives_pair F u
  have xpos := positive_at_edge F ((row x).mpr (Or.inl rfl))
  have ypos := positive_at_edge F ((row y).mpr (Or.inr rfl))
  have xcap := exterior_degree_cap F x
  have ycap := exterior_degree_cap F y
  omega

/-- No structural quotient hypotheses are required for the low-degree
parameter ranges. They follow directly from the two exterior neighbors. -/
theorem low_family_parameters (F : Family p s q) (hp : 0<p) (low : q=2 ∨ q=4) :
    (q=2 ∧ 3≤p ∧ p≤4) ∨ (q=4 ∧ 6≤p ∧ p≤8) := by
  have bound := endpoint_sum_bounds F hp
  rcases low with rfl | rfl
  · change 2≤4*p-7 ∧ 4*p-7 ≤ 2*(4*p/3) at bound
    exact Or.inl ⟨rfl,by omega,by omega⟩
  · change 2≤4*p-21 ∧ 4*p-21 ≤ 2*(4*p/5) at bound
    exact Or.inr ⟨rfl,by omega,by omega⟩

end Erdos552.ExteriorGraph

namespace Erdos552.ExteriorIncidence

def lambda (q p : Nat) := 4*p-(q*q+q+1)

/-- The sizes of the positive degree classes in the exterior incidence
graph of core edges. All possible weights here are at most six. -/
structure Counts (q p s : Nat) where
  n : Nat → Nat
  mass : n 1+2*n 2+3*n 3+4*n 4+5*n 5+6*n 6=8*p
  vertices : n 1+n 2+n 3+n 4+n 5+n 6≤s
  inactive : ∀ i, 0<i → (4*p/(q+1)<i ∨ lambda q p≤i) → n i=0
  paired : ∀ i, 0<i → i<lambda q p →
    i*n i=(lambda q p-i)*n (lambda q p-i)

def starClasses (n : Nat → Nat) : Prop :=
  n 1=12 ∧ n 2=0 ∧ n 3=0 ∧ n 4=3 ∧ n 5=0 ∧ n 6=0

def otherClasses (n : Nat → Nat) : Prop :=
  n 1=0 ∧ n 2=6 ∧ n 3=4 ∧ n 4=0 ∧ n 5=0 ∧ n 6=0

theorem two_quotient (p s : Nat) (c : Counts 2 p s)
    (lo : 2<p) (upper : p≤4) :
    p=3 ∧ (starClasses c.n ∨ otherClasses c.n) := by
  have possibilities : p=3 ∨ p=4 := by omega
  rcases possibilities with rfl | rfl
  · have mass := c.mass
    change c.n 1+2*c.n 2+3*c.n 3+4*c.n 4+5*c.n 5+6*c.n 6=24 at mass
    have z5 : c.n 5=0 := c.inactive 5 (by decide) (by unfold lambda; decide)
    have z6 : c.n 6=0 := c.inactive 6 (by decide) (by unfold lambda; decide)
    have h1 := c.paired 1 (by decide) (by unfold lambda; decide)
    change 1*c.n 1=4*c.n 4 at h1
    have h2 := c.paired 2 (by decide) (by unfold lambda; decide)
    change 2*c.n 2=3*c.n 3 at h2
    refine ⟨rfl,?_⟩
    unfold starClasses otherClasses
    omega
  · have mass := c.mass
    change c.n 1+2*c.n 2+3*c.n 3+4*c.n 4+5*c.n 5+6*c.n 6=32 at mass
    have z6 : c.n 6=0 := c.inactive 6 (by decide) (by unfold lambda; decide)
    have peer1 : c.n 8=0 := c.inactive 8 (by decide) (by unfold lambda; decide)
    have h1 := c.paired 1 (by decide) (by unfold lambda; decide)
    change 1*c.n 1=8*c.n 8 at h1
    rw [peer1] at h1
    have peer2 : c.n 7=0 := c.inactive 7 (by decide) (by unfold lambda; decide)
    have h2 := c.paired 2 (by decide) (by unfold lambda; decide)
    change 2*c.n 2=7*c.n 7 at h2
    rw [peer2] at h2
    have h3 := c.paired 3 (by decide) (by unfold lambda; decide)
    change 3*c.n 3=6*c.n 6 at h3
    have h4 := c.paired 4 (by decide) (by unfold lambda; decide)
    change 4*c.n 4=5*c.n 5 at h4
    omega

theorem four_quotient (p s : Nat) (c : Counts 4 p s)
    (positive : 21 < 4*p) (nonnegative : 5*(4*p-21)≤8*p) (size : p=6 → s≤33) : False := by
  have possibilities : p=6 ∨ p=7 ∨ p=8 := by omega
  rcases possibilities with rfl | rfl | rfl
  · have mass := c.mass
    change c.n 1+2*c.n 2+3*c.n 3+4*c.n 4+5*c.n 5+6*c.n 6=48 at mass
    have z3 : c.n 3=0 := c.inactive 3 (by decide) (by unfold lambda; decide)
    have z4 : c.n 4=0 := c.inactive 4 (by decide) (by unfold lambda; decide)
    have z5 : c.n 5=0 := c.inactive 5 (by decide) (by unfold lambda; decide)
    have z6 : c.n 6=0 := c.inactive 6 (by decide) (by unfold lambda; decide)
    have h1 := c.paired 1 (by decide) (by unfold lambda; decide)
    change 1*c.n 1=2*c.n 2 at h1
    have nodes := c.vertices
    have bound := size rfl
    omega
  · have mass := c.mass
    change c.n 1+2*c.n 2+3*c.n 3+4*c.n 4+5*c.n 5+6*c.n 6=56 at mass
    have z6 : c.n 6=0 := c.inactive 6 (by decide) (by unfold lambda; decide)
    have h1 := c.paired 1 (by decide) (by unfold lambda; decide)
    change 1*c.n 1=6*c.n 6 at h1
    have h2 := c.paired 2 (by decide) (by unfold lambda; decide)
    change 2*c.n 2=5*c.n 5 at h2
    have h3 := c.paired 3 (by decide) (by unfold lambda; decide)
    change 3*c.n 3=4*c.n 4 at h3
    omega
  · have mass := c.mass
    change c.n 1+2*c.n 2+3*c.n 3+4*c.n 4+5*c.n 5+6*c.n 6=64 at mass
    have peer1 : c.n 10=0 := c.inactive 10 (by decide) (by unfold lambda; decide)
    have h1 := c.paired 1 (by decide) (by unfold lambda; decide)
    change 1*c.n 1=10*c.n 10 at h1
    rw [peer1] at h1
    have peer2 : c.n 9=0 := c.inactive 9 (by decide) (by unfold lambda; decide)
    have h2 := c.paired 2 (by decide) (by unfold lambda; decide)
    change 2*c.n 2=9*c.n 9 at h2
    rw [peer2] at h2
    have peer3 : c.n 8=0 := c.inactive 8 (by decide) (by unfold lambda; decide)
    have h3 := c.paired 3 (by decide) (by unfold lambda; decide)
    change 3*c.n 3=8*c.n 8 at h3
    rw [peer3] at h3
    have peer4 : c.n 7=0 := c.inactive 7 (by decide) (by unfold lambda; decide)
    have h4 := c.paired 4 (by decide) (by unfold lambda; decide)
    change 4*c.n 4=7*c.n 7 at h4
    rw [peer4] at h4
    have h5 := c.paired 5 (by decide) (by unfold lambda; decide)
    change 5*c.n 5=6*c.n 6 at h5
    omega

/-- A positive even quotient degree at most four forces the triangle
quotient and exactly one of two exterior weight histograms. -/
theorem classify_low_counts (q p s : Nat) (degrees : q=2 ∨ q=4)
    (lo : q<p) (upper : p≤q*(q+1)/2+1) (size : s≤6*q+9)
    (positive : q*q+q+1 < 4*p) (nonnegative : (q+1)*lambda q p≤8*p)
    (c : Counts q p s) :
    q=2 ∧ p=3 ∧ (starClasses c.n ∨ otherClasses c.n) := by
  rcases degrees with rfl | rfl
  · exact ⟨rfl,two_quotient p s c lo upper⟩
  · exact False.elim (four_quotient p s c positive nonnegative (fun _ => size))

end Erdos552.ExteriorIncidence

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- Exact count of exterior vertices with a given number of core neighbors. -/
def weightCount (F : Family p s q) (i : Nat) := finiteSum (weightGroup F i)

private theorem six_cases (k : Nat) (cap : k≤6) :
    k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega

/-- Double-count all incidence endpoints after partitioning the exterior by weight. -/
theorem six_class_mass (F : Family p s q) (cap : ∀ v, coreNeighbors F v≤6) :
    weightCount F 1+2*weightCount F 2+3*weightCount F 3+4*weightCount F 4+
      5*weightCount F 5+6*weightCount F 6=8*p := by
  have h (v : Fin s) : weightGroup F 1 v+2*weightGroup F 2 v+3*weightGroup F 3 v+
      4*weightGroup F 4 v+5*weightGroup F 5 v+6*weightGroup F 6 v = coreNeighbors F v := by
    rcases six_cases _ (cap v) with h|h|h|h|h|h|h <;> simp [weightGroup,h]
  have total := sum_congr h
  simp only [sum_add,sum_scale,total_core_neighbors] at total
  exact total

theorem six_class_size (F : Family p s q) (cap : ∀ v, coreNeighbors F v≤6) :
    weightCount F 1+weightCount F 2+weightCount F 3+weightCount F 4+
      weightCount F 5+weightCount F 6≤s := by
  have h (v : Fin s) : weightGroup F 1 v+weightGroup F 2 v+weightGroup F 3 v+
      weightGroup F 4 v+weightGroup F 5 v+weightGroup F 6 v ≤ 1 := by
    rcases six_cases _ (cap v) with h|h|h|h|h|h|h <;> simp [weightGroup,h]
  have total := sum_mono h
  simp only [sum_add,sum_const,Nat.mul_one] at total
  exact total

private theorem unoccupied (F : Family p s q) (t : Nat) (h : weightCount F t=0) (v : Fin s) :
    coreNeighbors F v ≠ t := by
  intro hv
  have le := term_le (weightGroup F t) v
  change _ ≤ weightCount F t at le
  simp [weightGroup,hv,h] at le

/-- Exclusion of both incidence histograms at (q,p)=(2,3), directly on the host. -/
theorem triangle_histogram_excluded (F : Family 3 s 2)
    (hs : ExteriorIncidence.starClasses (weightCount F) ∨
      ExteriorIncidence.otherClasses (weightCount F)) : False := by
  apply triangle_distributions_impossible F
  rcases hs with h|h
  · obtain ⟨h1,h2,h3,_,_,_⟩ := h
    left
    refine ⟨?_,h1⟩
    intro v
    have cap := exterior_degree_cap F v
    change coreNeighbors F v≤4 at cap
    have := unoccupied F 2 h2 v
    have := unoccupied F 3 h3 v
    omega
  · obtain ⟨h1,h2,_,h4,_,_⟩ := h
    right
    refine ⟨?_,h2⟩
    intro v
    have cap := exterior_degree_cap F v
    change coreNeighbors F v≤4 at cap
    have := unoccupied F 1 h1 v
    have := unoccupied F 4 h4 v
    omega

theorem low_core_degree_cap (F : Family p s q) (hq : q=2 ∨ q=4)
    (upper : p≤q*(q+1)/2+1)
    (nonnegative : (q+1)*ExteriorIncidence.lambda q p≤8*p)
    (v : Fin s) : coreNeighbors F v≤6 := by
  have cap := exterior_degree_cap F v
  rcases hq with rfl|rfl
  · change p≤4 at upper
    change coreNeighbors F v ≤ 4*p/3 at cap
    omega
  · change 5*(4*p-21)≤8*p at nonnegative
    change coreNeighbors F v≤4*p/5 at cap
    omega

/-- Only edge balance and occupancy remain to construct the full incidence
counts from the input graph. Both smaller degree distributions are excluded. -/
theorem low_degree_from_incidence (F : Family p s q) (hq : q=2 ∨ q=4)
    (lo : q<p) (upper : p≤q*(q+1)/2+1) (size : s≤6*q+9)
    (positive : q*q+q+1 < 4*p) (nonnegative : (q+1)*ExteriorIncidence.lambda q p≤8*p)
    (inactive : ∀ i, 0<i → (4*p/(q+1)<i ∨ ExteriorIncidence.lambda q p≤i) → weightCount F i=0)
    (paired : ∀ i, 0<i → i<ExteriorIncidence.lambda q p →
      i*weightCount F i=(ExteriorIncidence.lambda q p-i)*weightCount F (ExteriorIncidence.lambda q p-i)) :
    False := by
  let cap := low_core_degree_cap F hq upper nonnegative
  let c : ExteriorIncidence.Counts q p s :=
    ⟨weightCount F,six_class_mass F cap,six_class_size F cap,inactive,paired⟩
  obtain ⟨qe,pe,classes⟩ := ExteriorIncidence.classify_low_counts q p s hq lo upper size positive nonnegative c
  subst q
  subst p
  exact triangle_histogram_excluded F classes

end Erdos552.ExteriorGraph

namespace Erdos552.ExteriorGraph

/-- A genuine C4-free host with a family of whole two-exterior leave squares
cannot have quotient degree 2 or 4 and the indicated component and exterior-size bounds. -/
theorem low_quotient_host_impossible {p s q : Nat} (F : Family p s q)
    (hq : q=2 ∨ q=4) (lo : q<p) (upper : p≤q*(q+1)/2+1) (size : s≤6*q+9) : False := by
  have hp : 0<p := by omega
  exact low_degree_from_incidence F hq lo upper size (principal_positive F hp)
    (principal_diagonal_bound F hp) (class_inactive F) (class_paired F)

end Erdos552.ExteriorGraph

namespace Erdos552.ExteriorGraph

abbrev active {p s q : Nat} (F : Family p s q) (w : Fin s) := 0<coreNeighbors F w

def internalAdj {p s q : Nat} (F : Family p s q) (w v : Fin s) :=
  if active F w ∧ active F v then F.adjacent (.inr w) (.inr v) else false

private theorem internal_sym {p s q : Nat} (F : Family p s q) (w v : Fin s) :
    internalAdj F w v=internalAdj F v w := by
  by_cases h : active F w ∧ active F v
  · simp only [internalAdj,if_pos h,if_pos (And.intro h.2 h.1)]
    exact F.symmetric _ _
  · have rev : ¬ (active F v ∧ active F w) := fun z => h ⟨z.2,z.1⟩
    simp only [internalAdj,if_neg h,if_neg rev]

private theorem internal_true {p s q : Nat} (F : Family p s q) {w v : Fin s}
    (h : internalAdj F w v=true) : active F w ∧ active F v ∧ F.adjacent (.inr w) (.inr v)=true := by
  unfold internalAdj at h
  split at h <;> simp_all

/-- The active exterior subgraph has at least 1+d(D−1) vertices if a vertex
has d active neighbors, each of which has at least D active neighbors. -/
theorem active_two_walk_bound {p s q : Nat} (F : Family p s q) (D : Nat) (w : Fin s)
    (hw : 0<coreNeighbors F w)
    (mindeg : ∀ v, 0<coreNeighbors F v → D≤finiteSum (fun u => (internalAdj F v u).toNat)) :
    let d := finiteSum (fun u => (internalAdj F w u).toNat)
    D*d+1 ≤ finiteSum (fun v => if 0<coreNeighbors F v then 1 else 0) + d := by
  let g := internalAdj F
  let d := finiteSum (fun u => (g w u).toNat)
  let walk (a b : Fin s) := finiteSum (fun z => (g a z).toNat*(g z b).toNat)
  have sym (a b : Fin s) : g a b = g b a := internal_sym F a b
  have sf : HostCubic.SquareFree (fun a b => g a b=true) := by
    intro a b x y ne ax bx ay by'
    have h := F.squareFree (.inr a) (.inr b) (.inr x) (.inr y) (by simpa using ne)
      (internal_true F ax).2.2 (internal_true F bx).2.2 (internal_true F ay).2.2 (internal_true F by').2.2
    exact Sum.inr.inj h
  have point (v : Fin s) : walk w v+(if v=w then 1 else 0) ≤
      (if 0<coreNeighbors F v then 1 else 0)+d*(if v=w then 1 else 0) := by
    by_cases h : v=w
    · subst v
      have e (z : Fin s) : (g w z).toNat*(g z w).toNat=(g w z).toNat := by
        rw [sym z w]; cases g w z <;> decide
      have hd : walk w w=d := sum_congr e
      simp [hd,hw,Nat.add_comm]
    · by_cases hc : ∃ z, g w z=true ∧ g v z=true
      · obtain ⟨z,az,bz⟩ := hc
        have eq := sum_congr (through_unique g sym sf (Ne.symm h) az bz)
        have id : walk w v=1 := eq.trans (sum_delta z)
        have hv : 0<coreNeighbors F v := (internal_true F bz).1
        simp [id,h,hv]
      · have e (z : Fin s) : (g w z).toNat*(g z v).toNat = 0 := by
          rw [sym z v]
          by_cases hz : g w z=true
          · have hv : g v z=false := Bool.eq_false_iff.mpr (fun f => hc ⟨z,hz,f⟩)
            simp [hv]
          · simp [Bool.eq_false_iff.mpr hz]
        have id : walk w v=0 := by change finiteSum _=0; rw [sum_congr e,sum_const,Nat.mul_zero]
        simp [id,h]
  have upper := sum_mono point
  rw [sum_add,sum_add,sum_scale,sum_delta,Nat.mul_one] at upper
  have lower : D*d≤finiteSum (walk w) := by
    change _≤finiteSum (fun v => finiteSum (fun u => (g w u).toNat*(g u v).toNat))
    rw [sum_swap]
    have row (z : Fin s) : D*(g w z).toNat ≤ finiteSum (fun v => (g w z).toNat*(g z v).toNat) := by
      rw [sum_scale]
      by_cases e : g w z=true
      · have hz : 0<coreNeighbors F z := (internal_true F e).2.1
        simpa [e] using mindeg z hz
      · simp [Bool.eq_false_iff.mpr e]
    have le := sum_mono row
    rw [sum_scale] at le
    exact le
  change D*d+1 ≤ _+d
  omega

/-- The graph with six marked squares and quotient degree four cannot be
four-cycle-free, whatever its number of exterior vertices. -/
theorem six_squares_four_impossible {s : Nat} (F : Family 6 s 4) : False := by
  have cap (v : Fin s) : coreNeighbors F v≤2 := by
    by_cases h : coreNeighbors F v≤2
    · exact h
    · have bad := class_inactive F (coreNeighbors F v) (by omega) (Or.inr (by change 3≤coreNeighbors F v; omega))
      have absent := unoccupied F _ bad v
      exact False.elim (absent rfl)
  have simple (v : Fin s) : coreNeighbors F v=0 ∨ coreNeighbors F v=1 ∨ coreNeighbors F v=2 := by
    have := cap v; omega
  have row (v : Fin s) : weightGroup F 1 v+2*weightGroup F 2 v=coreNeighbors F v := by
    rcases simple v with h|h|h <;> simp [weightGroup,h]
  have mass := sum_congr row
  rw [sum_add,sum_scale,total_core_neighbors] at mass
  have pair := class_paired F 1 (by decide) (by decide)
  change 1*weightCount F 1=2*weightCount F 2 at pair
  change weightCount F 1+2*weightCount F 2=48 at mass
  have cnt (v : Fin s) : (if 0<coreNeighbors F v then 1 else 0)=weightGroup F 1 v+weightGroup F 2 v := by
    rcases simple v with h|h|h <;> simp [weightGroup,h]
  have nodes := sum_congr cnt
  rw [sum_add] at nodes
  change finiteSum (fun v => if 0<coreNeighbors F v then 1 else 0)=weightCount F 1+weightCount F 2 at nodes
  have reg (v : Fin s) (hv : 0<coreNeighbors F v) : 7≤finiteSum (fun z => (internalAdj F v z).toNat) := by
    have bound (u : Fin s) : exteriorAdj F v u * coreNeighbors F u ≤ 2*(internalAdj F v u).toNat := by
      by_cases hu : 0<coreNeighbors F u
      · simp only [internalAdj,if_pos (And.intro hv hu),exteriorAdj]
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ (cap u)
      · have hz : coreNeighbors F u=0 := by omega
        simp [hz]
    have size := sum_mono bound
    rw [sum_scale] at size
    change exteriorApply F (coreNeighbors F) v ≤ 2*finiteSum (fun u => (internalAdj F v u).toNat) at size
    have eq := exterior_neighbor_equation F v
    change 5*coreNeighbors F v + exteriorApply F (coreNeighbors F) v=24 at eq
    have := cap v
    omega
  have pos : 0<weightCount F 1 := by omega
  obtain ⟨w,hw⟩ := class_nonempty F 1 pos
  have activeW : 0<coreNeighbors F w := by omega
  have high := reg w activeW
  have low := active_two_walk_bound F 7 w activeW reg
  dsimp only at low
  omega

end Erdos552.ExteriorGraph

namespace Erdos552.ExteriorGraph

/-- A nonempty C4-free host family of whole leave squares with two exterior
neighbors per marked vertex cannot have common host degree five or seven.
There are no size bounds on the given host or on the selected family. -/
theorem host_degree_five_or_seven_impossible {p s q : Nat} (F : Family p s q)
    (nonempty : 0<p) (degrees : q=2 ∨ q=4) : False := by
  have parameters := low_family_parameters F nonempty degrees
  have upper : p≤q*(q+1)/2+1 := by
    rcases parameters with ⟨rfl,_,h⟩|⟨rfl,_,h⟩ <;> omega
  have diagonal := principal_diagonal_bound F nonempty
  have cap := low_core_degree_cap F degrees upper diagonal
  let c : ExteriorIncidence.Counts q p s :=
    ⟨weightCount F,six_class_mass F cap,six_class_size F cap,class_inactive F,class_paired F⟩
  rcases parameters with ⟨rfl,lo,hi⟩ | ⟨rfl,_,_⟩
  · obtain ⟨rfl,classes⟩ := ExteriorIncidence.two_quotient p s c lo hi
    exact triangle_histogram_excluded F classes
  · by_cases six : p=6
    · subst p
      exact six_squares_four_impossible F
    · exact ExteriorIncidence.four_quotient p s c (principal_positive F nonempty) diagonal (fun e => (six e).elim)

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.host_degree_five_or_seven_impossible
