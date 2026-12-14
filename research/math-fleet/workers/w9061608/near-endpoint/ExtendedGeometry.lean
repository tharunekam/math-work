import Extension
import Resolution
import LocalRules

/-! Interpret clauses using actual degrees, forced endpoint coverage, and a longest path. -/
namespace W9061608.GraphResolution.ExtendedGeometry
open SimpleGraph W402.LongestPath W402.LongestPath.Fixed

structure LocalHypotheses {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Prop where
  floor : ∀ v, 2 ≤ G.degree v
  exceptions : ∀ v, G.degree v = 2 → v = a ∨ v = b
  separated : ∀ x y, G.degree x = 2 → G.degree y = 2 → ¬ G.Adj x y
  near : ∀ x y, G.degree x = 2 → G.Adj x y → G.degree y ≤ 3
  independent : ∀ x y, 4 ≤ G.degree x → 4 ≤ G.degree y → ¬ G.Adj x y
  free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G

inductive Feature where
  | edge (u v : Nat)
  | two (u : Nat)
  | high (u : Nat)
  | covered (u : Nat)
  | unused
deriving DecidableEq

structure Data where
  decode : Nat → Feature
  clause : Clause

def Data.seen (f : Data) (sign : Bool) (a : Feature) : Bool :=
  f.clause.any fun l => decide (l.sign = sign ∧ f.decode l.var = a)

def Data.edge (f : Data) (sign : Bool) (i j : Nat) : Bool :=
  f.seen sign (.edge i j) || f.seen sign (.edge j i)

def Data.diagram (f : Data) (n : Nat) : Diagram where
  size := n
  edge i j := (pathDiagram n).edge i j || f.edge false i j
  marked i := f.seen false (.two i)

def Data.allowed (f : Data) (n : Nat) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => u ≠ v ∧ f.edge true u.val v.val = false ∧
    (W402.EndpointMasks.forbiddenEndpoints (pathDiagram n).neighbors u.val).testBit v.val = false

def Data.lower (f : Data) (u : Nat) : Nat :=
  if f.seen false (.high u) then 4 else if f.seen true (.two u) then 3 else 2

def Data.upper (f : Data) (n u : Nat) : Nat :=
  if f.seen false (.two u) then 2 else if f.seen true (.high u) then 3 else n

private theorem label_fin {V : Type} {d : Diagram} {adj : V → V → Prop}
    {degree : V → Nat} (r : d.Real adj degree) (fallback : V) (i : Fin d.size) :
    d.label r fallback i.val = r.name i := by
  change (if h : i.val < d.size then r.name ⟨i.val,h⟩ else fallback) = r.name i
  rw [dif_pos i.isLt]

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : Nat} (real : (pathDiagram n).Real G.Adj (fun v => G.degree v)) (z : V)

private theorem named_label (u : Fin n) :
    (pathDiagram n).label real z u.val = real.name u :=
  label_fin real z u

def AllNamed (p : V) : Prop := ∀ w : V, G.Adj p w → ∃ j : Fin n, real.name j = w

private noncomputable def coverage (p : V) : Bool := by
  classical
  exact decide (AllNamed G real p)

private theorem coverage_iff (p : V) : coverage G real p = true ↔ AllNamed G real p := by
  classical
  simp only [coverage, decide_eq_true_eq]

noncomputable def observe : Feature → Bool
  | .edge u v => decide (G.Adj ((pathDiagram n).label real z u) ((pathDiagram n).label real z v))
  | .two u => decide (G.degree ((pathDiagram n).label real z u) = 2)
  | .high u => decide (4 ≤ G.degree ((pathDiagram n).label real z u))
  | .covered u => coverage G real ((pathDiagram n).label real z u)
  | .unused => false

noncomputable def values (f : Data) (x : Nat) : Bool := observe G real z (f.decode x)

private theorem seen_value {f : Data} (fail : ¬ Satisfies (values G real z f) f.clause)
    (s : Bool) (a : Feature) (witness : f.seen s a = true) :
    observe G real z a = !s := by
  obtain ⟨l,mem,test⟩ := List.any_eq_true.mp witness
  obtain ⟨assigned,kind⟩ := of_decide_eq_true test
  have different : observe G real z a ≠ s := by
    intro h
    apply fail
    refine ⟨l,mem,?_⟩
    change observe G real z (f.decode l.var) = l.sign
    rw [assigned,kind,h]
  cases s <;> cases h : observe G real z a <;> simp_all

private theorem named_edge {f : Data} (fail : ¬ Satisfies (values G real z f) f.clause)
    (u v : Fin n) (pos : f.edge false u.val v.val = true) : G.Adj (real.name u) (real.name v) := by
  rcases Bool.or_eq_true_iff.mp pos with h | h
  · have yes := of_decide_eq_true (seen_value G real z fail false (.edge u.val v.val) h)
    simpa only [named_label G real z u,named_label G real z v] using yes
  · have yes := of_decide_eq_true (seen_value G real z fail false (.edge v.val u.val) h)
    exact (by simpa only [named_label G real z u,named_label G real z v] using yes : G.Adj (real.name v) (real.name u)).symm

private theorem no_named_edge {f : Data} (fail : ¬ Satisfies (values G real z f) f.clause)
    (u v : Fin n) (absent : f.edge true u.val v.val = true) : ¬ G.Adj (real.name u) (real.name v) := by
  rcases Bool.or_eq_true_iff.mp absent with h | h
  · have no := of_decide_eq_false (seen_value G real z fail true (.edge u.val v.val) h)
    simpa only [named_label G real z u,named_label G real z v] using no
  · have no := of_decide_eq_false (seen_value G real z fail true (.edge v.val u.val) h)
    intro yes
    apply no
    simpa only [named_label G real z u,named_label G real z v] using yes.symm

private theorem labeled_two {f : Data} (fail : ¬ Satisfies (values G real z f) f.clause)
    (u : Fin n) (h : f.seen false (.two u.val) = true) : G.degree (real.name u) = 2 := by
  have yes : G.degree ((pathDiagram n).label real z u.val) = 2 :=
    of_decide_eq_true (seen_value G real z fail false (.two u.val) h)
  exact Eq.mp (congrArg (fun v : V => G.degree v = 2) (named_label G real z u)) yes

private theorem labeled_large {f : Data} (fail : ¬ Satisfies (values G real z f) f.clause)
    (u : Fin n) (h : f.seen false (.high u.val) = true) : 4 ≤ G.degree (real.name u) := by
  have yes : 4 ≤ G.degree ((pathDiagram n).label real z u.val) :=
    of_decide_eq_true (seen_value G real z fail false (.high u.val) h)
  exact Eq.mp (congrArg (fun v : V => 4 ≤ G.degree v) (named_label G real z u)) yes

private def placed {f : Data} (fail : ¬ Satisfies (values G real z f) f.clause) :
    (f.diagram n).Real G.Adj (fun v => G.degree v) where
  name := real.name
  holds := by
    intro u v known
    rcases Bool.or_eq_true_iff.mp known with spine | extra
    · exact real.holds u v spine
    · exact named_edge G real z fail u v extra
  two := fun u hit => labeled_two G real z fail u hit

private theorem degree_lower {a b : V} (rules : LocalHypotheses G a b) {f : Data}
    (fail : ¬ Satisfies (values G real z f) f.clause) (u : Fin n) :
    f.lower u.val ≤ G.degree (real.name u) := by
  unfold Data.lower
  by_cases high : f.seen false (.high u.val) = true
  · rw [if_pos high]
    exact labeled_large G real z fail u high
  · rw [if_neg high]
    by_cases ordinary : f.seen true (.two u.val) = true
    · rw [if_pos ordinary]
      have no : G.degree ((pathDiagram n).label real z u.val) ≠ 2 :=
        of_decide_eq_false (seen_value G real z fail true (.two u.val) ordinary)
      have noTwo : G.degree (real.name u) ≠ 2 :=
        Eq.mp (congrArg (fun v : V => G.degree v ≠ 2) (named_label G real z u)) no
      have floor := rules.floor (real.name u)
      omega
    · rw [if_neg ordinary]
      exact rules.floor _

private theorem named_allowed {a b : V} (rules : LocalHypotheses G a b) {f : Data}
    (fail : ¬ Satisfies (values G real z f) f.clause) (u v : Fin n)
    (edge : G.Adj (real.name u) (real.name v)) : v ∈ f.allowed n u := by
  have absent : f.edge true u.val v.val = false := by
    cases h : f.edge true u.val v.val with
    | false => rfl
    | true => exact False.elim (no_named_edge G real z fail u v h edge)
  have adj : G.Adj ((pathDiagram n).label real z u.val) ((pathDiagram n).label real z v.val) := by
    simpa only [named_label G real z u,named_label G real z v] using edge
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,absent,?_⟩
  · exact fun same => edge.ne (congrArg real.name same)
  · exact Diagram.real_target_survives_cycles G real z u.isLt rules.free adj

private theorem covered_bound {a b : V} (rules : LocalHypotheses G a b) {f : Data}
    (fail : ¬ Satisfies (values G real z f) f.clause) (u : Fin n)
    (covers : AllNamed G real (real.name u)) :
    G.degree (real.name u) ≤ (f.allowed n u).card := by
  have sub : G.neighborFinset (real.name u) ⊆ (f.allowed n u).map real.name := by
    intro w member
    have adj := (G.mem_neighborFinset _ _).mp member
    obtain ⟨j,rfl⟩ := covers w adj
    exact Finset.mem_map.mpr ⟨j,named_allowed G real z rules fail u j adj,rfl⟩
  let e : Fin n ↪ V := real.name
  have bound : (G.neighborFinset (real.name u)).card ≤ ((f.allowed n u).map e).card :=
    Finset.card_le_card sub
  have mapped : ((f.allowed n u).map e).card = (f.allowed n u).card :=
    Finset.card_map e
  calc
    G.degree (real.name u) = (G.neighborFinset (real.name u)).card :=
      (card_neighborFinset_eq_degree G (real.name u)).symm
    _ ≤ ((f.allowed n u).map e).card := bound
    _ = (f.allowed n u).card := mapped


end

inductive Reason (n : Nat) where
  | absent (u v : Fin n)
  | three
  | adjacent (u v : Fin n)
  | near (u v : Fin n)
  | independent (u v : Fin n)
  | over (u : Fin n)
  | short (u : Fin n)
  | expose (u : Fin n) (prefixList : List Nat)
  | outside (u : Fin n) (front : List Nat)
  | cycle (u v : Fin n)

def Reason.check {n : Nat} (f : Data) : Reason n → Bool
  | .absent u v => decide ((f.diagram n).edge u.val v.val = true ∧ f.edge true u.val v.val = true)
  | .three => decide (2 < (f.diagram n).markSet.card)
  | .adjacent u v => decide (f.seen false (.two u.val) = true ∧ f.seen false (.two v.val) = true ∧
      (f.diagram n).edge u.val v.val = true)
  | .near u v => decide (f.seen false (.two u.val) = true ∧ f.seen false (.high v.val) = true ∧
      (f.diagram n).edge u.val v.val = true)
  | .independent u v => decide (f.seen false (.high u.val) = true ∧ f.seen false (.high v.val) = true ∧
      (f.diagram n).edge u.val v.val = true)
  | .over u => decide (f.upper n u.val < ((f.diagram n).knownRow u).card)
  | .short u => decide (f.seen false (.covered u.val) = true ∧ (f.allowed n u).card < f.lower u.val)
  | .outside u front => f.seen true (.covered u.val) && W9061608.LongestExtension.check (f.diagram n) n u front
  | .expose u prefixList => f.seen true (.covered u.val) && (f.diagram n).exposed n u.val [prefixList]
  | .cycle u v => decide ((f.diagram n).edge u.val v.val = true ∧
      (W402.EndpointMasks.forbiddenEndpoints (f.diagram n).neighbors u.val).testBit v.val = true)

theorem reason_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : Nat} (real : (pathDiagram n).Real G.Adj (fun v => G.degree v)) (z : V)
    {a b : V} (rules : LocalHypotheses G a b) (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ n)
    (f : Data) (r : Reason n) (checked : r.check f = true) :
    Satisfies (values G real z f) f.clause := by
  classical
  by_contra fail
  let live := placed G real z fail
  have known (u v : Fin n) (edge : (f.diagram n).edge u.val v.val = true) :
      G.Adj (real.name u) (real.name v) := live.holds u v edge
  cases r with
  | absent u v =>
    obtain ⟨yes,no⟩ := of_decide_eq_true checked
    exact no_named_edge G real z fail u v no (known u v yes)
  | three =>
    have bound := at_most_two_marks live.name (f.diagram n).markSet a b
      (fun i mem => rules.exceptions _ (live.two i (Finset.mem_filter.mp mem).2))
    exact (Nat.not_lt_of_ge bound) (of_decide_eq_true checked)
  | adjacent u v =>
    obtain ⟨hu,hv,edge⟩ := of_decide_eq_true checked
    exact rules.separated _ _ (labeled_two G real z fail u hu) (labeled_two G real z fail v hv) (known u v edge)
  | near u v =>
    obtain ⟨hu,hv,edge⟩ := of_decide_eq_true checked
    have cap := rules.near _ _ (labeled_two G real z fail u hu) (known u v edge)
    have lower := labeled_large G real z fail v hv
    omega
  | independent u v =>
    obtain ⟨hu,hv,edge⟩ := of_decide_eq_true checked
    exact rules.independent _ _ (labeled_large G real z fail u hu) (labeled_large G real z fail v hv) (known u v edge)
  | «over» u =>
    have tooMany : f.upper n u.val < ((f.diagram n).knownRow u).card := of_decide_eq_true checked
    have counted : ((f.diagram n).knownRow u).card ≤ G.degree (real.name u) := Diagram.known_degree_le G live u
    unfold Data.upper at tooMany
    by_cases two : f.seen false (.two u.val) = true
    · rw [if_pos two] at tooMany
      have eq := labeled_two G real z fail u two
      omega
    · rw [if_neg two] at tooMany
      by_cases small : f.seen true (.high u.val) = true
      · rw [if_pos small] at tooMany
        have no : ¬ 4 ≤ G.degree ((pathDiagram n).label real z u.val) :=
          of_decide_eq_false (seen_value G real z fail true (.high u.val) small)
        have noLarge : ¬ 4 ≤ G.degree (real.name u) :=
          Eq.mp (congrArg (fun v : V => ¬ 4 ≤ G.degree v) (named_label G real z u)) no
        omega
      · rw [if_neg small] at tooMany
        have all : ((f.diagram n).knownRow u).card ≤ n := by
          let s : Finset (Fin n) := (f.diagram n).knownRow u
          have h : s.card ≤ Fintype.card (Fin n) := Finset.card_le_univ s
          exact h.trans_eq (Fintype.card_fin n)
        omega
  | short u =>
    obtain ⟨hit,low⟩ := of_decide_eq_true checked
    have yes := seen_value G real z fail false (.covered u.val) hit
    have cov : coverage G real (real.name u) = true := by
      change coverage G real ((pathDiagram n).label real z u.val) = true at yes
      exact Eq.mp (congrArg (fun v : V => coverage G real v = true) (named_label G real z u)) yes
    have bound := covered_bound G real z rules fail u ((coverage_iff G real _).mp cov)
    exact (Nat.not_lt_of_ge (degree_lower G real z rules fail u)) (bound.trans_lt low)
  | outside u front =>
    obtain ⟨flag,path⟩ := Bool.and_eq_true_iff.mp checked
    have yes : AllNamed G real (real.name u) :=
      W9061608.LongestExtension.covered_of_check G live n u front path maximal rules.floor rules.free
    have no := seen_value G real z fail true (.covered u.val) flag
    have zero : coverage G real (real.name u) = false := by
      change coverage G real ((pathDiagram n).label real z u.val) = false at no
      exact Eq.mp (congrArg (fun v : V => coverage G real v = false) (named_label G real z u)) no
    have one := (coverage_iff G real _).mpr yes
    simp [zero] at one
  | expose u prefixList =>
    obtain ⟨flag,path⟩ := Bool.and_eq_true_iff.mp checked
    have yes : AllNamed G real (real.name u) := by
      intro w edge
      obtain ⟨j,_,same⟩ := Diagram.cover_exposed_endpoint live n u [prefixList] path maximal edge
      exact ⟨j,same⟩
    have no := seen_value G real z fail true (.covered u.val) flag
    have zero : coverage G real (real.name u) = false := by
      change coverage G real ((pathDiagram n).label real z u.val) = false at no
      exact Eq.mp (congrArg (fun v : V => coverage G real v = false) (named_label G real z u)) no
    have one := (coverage_iff G real _).mpr yes
    simp [zero] at one
  | cycle u v =>
    obtain ⟨edge,hit⟩ := of_decide_eq_true checked
    have adj : G.Adj ((f.diagram n).label live z u.val) ((f.diagram n).label live z v.val) := by
      simpa only [label_fin live z u,label_fin live z v] using live.holds u v edge
    have clear := Diagram.real_target_survives_cycles G live z u.isLt rules.free adj
    rw [hit] at clear
    contradiction

def checkBase (n base : Nat) (decode : Nat → Feature) (db : Nat → Clause) (r : Nat → Reason n) : Bool :=
  (List.range base).all fun i => (r i).check ⟨decode,db i⟩

theorem exclude_path {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : Nat} (real : (pathDiagram n).Real G.Adj (fun v => G.degree v)) (z : V)
    {a b : V} (rules : LocalHypotheses G a b) (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ n)
    (decode : Nat → Feature) (db : Nat → Clause) (hints : Nat → List Nat) (reason : Nat → Reason n)
    (base stop : Nat) (empty : db stop = [])
    (geometry : checkBase n base decode db reason = true) (boolean : audit db hints base stop = true) : False := by
  apply refutation db hints base stop empty boolean (fun x => observe G real z (decode x))
  intro i hi
  exact reason_sound G real z rules maximal ⟨decode,db i⟩ (reason i)
    (List.all_eq_true.mp geometry i (List.mem_range.mpr hi))

def LongestObstruction (n : Nat) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_real : (pathDiagram n).Real G.Adj (fun v => G.degree v)) (_z : V) {a b : V},
    LocalHypotheses G a b → (∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ n) → False

theorem force_cycle {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (xs : List V) (longest : Longest G.Adj xs) (obstruction : LongestObstruction xs.length)
    (floor : ∀ v, 2 ≤ G.degree v) (exceptions : ∀ v, G.degree v = 2 → v = a ∨ v = b)
    (separated : ∀ x y, G.degree x = 2 → G.degree y = 2 → ¬ G.Adj x y)
    (near : ∀ x y, G.degree x = 2 → G.Adj x y → G.degree y ≤ 3)
    (independent : ∀ x y, 4 ≤ G.degree x → 4 ≤ G.degree y → ¬ G.Adj x y) :
    ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G := by
  classical
  by_contra absent
  obtain ⟨real⟩ := real_pathDiagram (fun v => G.degree v) (fun h => h.symm) longest
  have rules : LocalHypotheses G a b :=
    ⟨floor,exceptions,separated,near,independent,fun e lower cycle => absent ⟨e,lower,cycle⟩⟩
  exact obstruction G real a rules longest.maximal

end W9061608.GraphResolution.ExtendedGeometry
