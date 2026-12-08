import Init

namespace SunFifteenAvoidance

abbrev Hit := Nat → Bool

/-- An ordinary mask has no repeated hits at distances 1, 2, 3, 4, or 6. -/
def Separate (h : Hit) : Prop :=
  ∀ i j : Nat, i < j → j < 15 → h i = true → h j = true → 5 ≤ j-i ∧ j-i ≠ 6

/-- A special mask occupies one residue class of offsets modulo three. -/
def Special (h : Hit) : Prop :=
  ∃ a < 3, ∀ i : Nat, i < 15 → h i = true → i%3=a

private theorem filter_mono {f g : α → Bool} (l : List α)
    (h : ∀ x ∈ l, f x=true → g x=true) : (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have head := h x (List.mem_cons_self ..)
    cases hf : f x <;> cases hg : g x <;> simp_all <;> omega

theorem special_bound {h : Hit} (hs : Special h) : ((List.range 15).filter h).length ≤ 5 := by
  obtain ⟨a,ha,res⟩ := hs
  have bound := filter_mono (f:=h) (g:= fun d => decide (d%3=a)) (List.range 15)
    (fun d mem hd => decide_eq_true (res d (List.mem_range.mp mem) hd))
  have t : ∀ k : Fin 3, ((List.range 15).filter (fun d => decide (d%3=k.val))).length=5 :=
    by decide +kernel
  have eq := t ⟨a,ha⟩
  exact (show ((List.range 15).filter (fun d => decide (d%3=a))).length=5 from eq) ▸ bound

private theorem at_most_one (l : List Nat) (h : Hit) (nd : l.Nodup)
    (unique : ∀ i ∈ l, ∀ j ∈ l, h i=true → h j=true → i=j) : (l.filter h).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    cases hx : h x with
    | false =>
      simpa [hx] using ih tail (fun i hi j hj => unique i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
    | true =>
      have empty : xs.filter h=[] := List.filter_eq_nil_iff.mpr (by
        intro i mem hit
        have eq := unique x (List.mem_cons_self ..) i (List.mem_cons_of_mem _ mem) hx hit
        exact absent (eq ▸ mem))
      simp [hx,empty]

private theorem interval_bound {h : Hit} (sep : Separate h) (s : Nat) (limit : s+5≤15) :
    ((List.range' s 5).filter h).length ≤ 1 := by
  apply at_most_one _ _ (List.nodup_range' ..)
  intro i hi j hj x y
  obtain ⟨u,hu,rfl⟩ := List.mem_range'.mp hi
  obtain ⟨v,hv,rfl⟩ := List.mem_range'.mp hj
  rcases Nat.lt_trichotomy (s+1*u) (s+1*v) with lt|eq|lt
  · have near := (sep _ _ lt (by omega) x y).1
    omega
  · exact eq
  · have near := (sep _ _ lt (by omega) y x).1
    omega

theorem ordinary_bound {h : Hit} (sep : Separate h) : ((List.range 15).filter h).length ≤ 3 := by
  have partition : List.range 15=List.range' 0 5 ++ List.range' 5 5 ++ List.range' 10 5 := by decide
  rw [partition]
  simp only [List.filter_append,List.length_append]
  have a := interval_bound sep 0 (by decide)
  have b := interval_bound sep 5 (by decide)
  have c := interval_bound sep 10 (by decide)
  omega

private theorem triple_bound {h : Hit} (sep : Separate h) (t : Nat) (limit : t<3) :
    ((List.range' t 3 3).filter h).length ≤ 1 := by
  apply at_most_one _ _ (List.nodup_range' 3 (by decide))
  intro i hi j hj x y
  obtain ⟨u,hu,rfl⟩ := List.mem_range'.mp hi
  obtain ⟨v,hv,rfl⟩ := List.mem_range'.mp hj
  rcases Nat.lt_trichotomy (t+3*u) (t+3*v) with lt|eq|lt
  · have near := sep _ _ lt (by omega) x y
    omega
  · exact eq
  · have near := sep _ _ lt (by omega) y x
    omega

private theorem sum_plus (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x+g x)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih];omega

private theorem indicator (l : List α) (f : α → Bool) :
    (l.map (fun x => if f x then 1 else 0)).sum=(l.filter f).length := by
  induction l with
  | nil => simp
  | cons x xs ih => cases eq : f x <;> simp [eq,ih,Nat.add_comm]

private theorem incidences (ds : List Nat) (labels : List α) (hit : α → Hit) :
    (ds.map (fun d => (labels.filter (fun p => hit p d)).length)).sum =
    (labels.map (fun p => (ds.filter (hit p)).length)).sum := by
  induction labels with
  | nil => induction ds with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  | cons p ps ih =>
    have head (d : Nat) : ((p::ps).filter (fun q => hit q d)).length =
        (if hit p d then 1 else 0)+(ps.filter (fun q => hit q d)).length := by
      cases h : hit p d <;> simp [h,Nat.add_comm]
    simp only [head, List.map_cons,List.sum_cons]
    rw [sum_plus,indicator,ih]

private theorem lower_sum (l : List Nat) (f : Nat → Nat) (k : Nat) (h : ∀ d∈l, k≤f d) :
    k*l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have head := h x (List.mem_cons_self ..)
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
    omega

private theorem partition (labels : List α) (special : α → Bool) :
    (labels.filter special).length + (labels.filter (fun p => !(special p))).length=labels.length := by
  induction labels with
  | nil => simp
  | cons p ps ih => cases h : special p <;> simp [h] <;> omega

private theorem capacity (ds : List Nat) (labels : List α) (special : α → Bool) (hit : α → Hit)
    (S O : Nat) (hs : ∀ p∈labels, special p=true → (ds.filter (hit p)).length≤S)
    (ho : ∀ p∈labels, special p=false → (ds.filter (hit p)).length≤O) :
    (ds.map (fun d => (labels.filter (fun p => hit p d)).length)).sum ≤
    S*(labels.filter special).length + O*(labels.filter (fun p => !(special p))).length := by
  rw [incidences]
  induction labels with
  | nil => simp
  | cons p ps ih =>
    have tail := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      (fun q hq => ho q (List.mem_cons_of_mem _ hq))
    have s := hs p (List.mem_cons_self ..)
    have o := ho p (List.mem_cons_self ..)
    cases h : special p <;> simp [h,Nat.mul_succ] at * <;> omega

/-- Fifteen offsets with two hits apiece need at least nine labels when at most two
labels are special. A special mask hits at most five offsets and an ordinary one three. -/
theorem nine_labels (labels : List α) (special : α → Bool) (hit : α → Hit)
    (few : (labels.filter special).length≤2)
    (hs : ∀ p∈labels, special p=true → Special (hit p))
    (ho : ∀ p∈labels, special p=false → Separate (hit p))
    (doubleHits : ∀ d<15, 2≤(labels.filter (fun p => hit p d)).length) : 9≤labels.length := by
  have cap := capacity (List.range 15) labels special hit 5 3
    (fun p mem s => special_bound (hs p mem s))
    (fun p mem o => ordinary_bound (ho p mem o))
  have low := lower_sum (List.range 15) (fun d => (labels.filter (fun p => hit p d)).length) 2
    (fun d mem => doubleHits d (List.mem_range.mp mem))
  have parts := partition labels special
  simp only [List.length_range] at low
  omega

private theorem pair_of_length_two {xs : List α} (h : xs.length=2) : ∃ p q, xs=[p,q] := by
  cases xs with
  | nil => simp at h
  | cons p ps =>
    have len : ps.length=1 := by simpa using h
    obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨p,q,rfl⟩

/-- At least one of fifteen offsets avoids all four masks, including when two
different special masks rule out two entire classes modulo three. -/
theorem avoid (labels : List α) (special : α → Bool) (hit : α → Hit)
    (size : labels.length≤4) (few : (labels.filter special).length≤2)
    (hs : ∀ p∈labels, special p=true → Special (hit p))
    (ho : ∀ p∈labels, special p=false → Separate (hit p)) :
    ∃ d<15, ∀ p∈labels, hit p d=false := by
  apply Classical.byContradiction
  intro no
  have every (d : Nat) (hd : d<15) : 1≤(labels.filter (fun p => hit p d)).length := by
    by_cases positive : 0<(labels.filter (fun p => hit p d)).length
    · exact positive
    · have empty : labels.filter (fun p => hit p d)=[] := List.length_eq_zero_iff.mp (by omega)
      exact False.elim (no ⟨d,hd,fun p mem => Bool.eq_false_iff.mpr (List.filter_eq_nil_iff.mp empty p mem)⟩)
  have parts := partition labels special
  by_cases one : (labels.filter special).length≤1
  · have cap := capacity (List.range 15) labels special hit 5 3
      (fun p mem s => special_bound (hs p mem s))
      (fun p mem o => ordinary_bound (ho p mem o))
    have low := lower_sum (List.range 15) (fun d => (labels.filter (fun p => hit p d)).length) 1
      (fun d mem => every d (List.mem_range.mp mem))
    simp only [List.length_range] at low
    omega
  · obtain ⟨p,q,pair⟩ := pair_of_length_two (xs:=labels.filter special) (by omega)
    have pMem : p∈labels.filter special := pair ▸ (by simp)
    have qMem : q∈labels.filter special := pair ▸ (by simp)
    obtain ⟨mp,sp⟩ := List.mem_filter.mp pMem
    obtain ⟨mq,sq⟩ := List.mem_filter.mp qMem
    obtain ⟨a,ha,sa⟩ := hs p mp sp
    obtain ⟨b,hb,sb⟩ := hs q mq sq
    have table : ∀ u v : Fin 3, ∃ k : Fin 3, k.val≠u.val ∧ k.val≠v.val := by decide +kernel
    obtain ⟨t,hta,htb⟩ := table ⟨a,ha⟩ ⟨b,hb⟩
    let ds := List.range' t.val 3 3
    have offset {i : Nat} (mem : i∈ds) : i<15 ∧ i%3=t.val := by
      obtain ⟨u,hu,rfl⟩ := List.mem_range'.mp mem
      have bound := t.isLt
      omega
    have zero (x) (mem : x∈labels) (is : special x=true) : (ds.filter (hit x)).length≤0 := by
      have belongs : x∈[p,q] := pair ▸ List.mem_filter.mpr ⟨mem,is⟩
      have empty : ds.filter (hit x)=[] := List.filter_eq_nil_iff.mpr (by
        intro d md hd
        obtain ⟨lt,rem⟩ := offset md
        simp only [List.mem_cons,List.not_mem_nil,or_false] at belongs
        rcases belongs with rfl|rfl
        · exact hta (rem.symm.trans (sa d lt hd))
        · exact htb (rem.symm.trans (sb d lt hd)))
      simp [empty]
    have cap := capacity ds labels special hit 0 1 zero
      (fun x mem o => triple_bound (ho x mem o) t.val t.isLt)
    have low := lower_sum ds (fun d => (labels.filter (fun p => hit p d)).length) 1
      (fun d mem => every d (offset mem).1)
    have len : ds.length=3 := List.length_range'
    rw [len] at low
    omega

end SunFifteenAvoidance
