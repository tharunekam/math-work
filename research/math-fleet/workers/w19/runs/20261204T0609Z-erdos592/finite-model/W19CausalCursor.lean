/- SPDX-License-Identifier: Apache-2.0
The physical node-cursor split, allocation and plain prefix lemmas are
the accepted Erdős 591 cursor, @aliuyar1234, upstream
618a8ba165fb9d0097808c5bf546444d1790f289. Reused with the exact
same scripts and the fleet's generic positive-child constructor.
-/
import W19ScriptHeader
import W19MarkedCuts
namespace W19CausalCursor
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader W19ScriptHeader

private theorem bindAssocScript {A B C : Type} (p : Script A) (k : A → Script B)
    (h : B → Script C) : (p.bind k).bind h = p.bind (fun x => (k x).bind h) := by
  induction p with
  | done => rfl
  | cut p ih => exact congrArg cut ih
  | builder p ih => exact congrArg builder (funext ih)
  | architect p ih => exact congrArg architect (funext ih)

private def Allocate (f : ℕ → ℕ) : ℕ → (List ℕ → ℕ → Prop) → Prop
  | 0, K => ∀ᶠ i in atTop, K [] (f i)
  | n+1, K => ∀ᶠ i in atTop, Allocate f n (fun ms => K (f i :: ms))

-- This applies on either side of a hand-off. The continuation can include
-- all other positions in play and the clock of the game reading this header.
private theorem allocateIndices {A : Type} (f : ℕ → ℕ) (live : Script A → ℕ → Prop)
    (step : ∀ t last, live (.builder t) last → ∀ᶠ i in atTop, live (t (f i)) (f i))
    (n : ℕ) (k : List ℕ → ℕ → Script A) (last : ℕ)
    (h : live ((indices n).bind (fun ms => .builder (k ms))) last) :
    Allocate f n (fun ms total => live (k ms total) total) := by
  induction n generalizing k last with
  | zero => exact step _ _ h
  | succ n ih =>
    apply (step _ _ h).mono
    intro i hi
    apply ih (fun ms => k (f i :: ms)) (f i)
    simpa only [bindAssocScript, Script.bind] using hi

private theorem mergeAllocations (f : ℕ → ℕ) (hf : StrictMono f) (plan : List HeaderReader)
    (P Q : List ℕ → ℕ → Prop) (hp : Allocate f (headerCount false plan) P)
    (hq : Allocate f (headerCount true plan) Q) (floor : ℕ) :
    ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ), xs.map Prod.fst = plan ∧
      (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
      P (headerIndices false xs) total ∧ Q (headerIndices true xs) total := by
  have fresh (a : ℕ) : ∀ᶠ i in atTop, a < f i :=
    (eventually_gt_atTop a).mono fun i h => h.trans_le (hf.id_le i)
  induction plan generalizing P Q floor with
  | nil =>
    obtain ⟨i,hi,hi',hfresh⟩ := (hp.and (hq.and (fresh floor))).exists
    exact ⟨[],f i,rfl,by simpa using hfresh,hi,hi'⟩
  | cons r rs ih =>
    have consStep (v : ℕ) (hv : floor < v) (xs : List (HeaderReader × ℕ)) (t : ℕ)
        (h : (v :: (xs.map Prod.snd ++ [t])).Pairwise (· < ·)) :
        (floor :: (((r,v)::xs).map Prod.snd ++ [t])).Pairwise (· < ·) := by
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro x hx
      change x ∈ v :: (xs.map Prod.snd ++ [t]) at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact hv.trans ((List.pairwise_cons.mp h).1 x hx)
    cases r with
    | first =>
      change ∀ᶠ i in atTop, Allocate f (headerCount false rs) (fun m => P (f i :: m)) at hp
      obtain ⟨i,hi,hl⟩ := (hp.and (fresh floor)).exists
      obtain ⟨xs,t,hxs,hs,hp',hq'⟩ := ih _ _ hi hq (f i)
      exact ⟨(.first,f i)::xs,t,congrArg _ hxs,consStep _ hl _ _ hs,hp',hq'⟩
    | second =>
      change ∀ᶠ i in atTop, Allocate f (headerCount true rs) (fun m => Q (f i :: m)) at hq
      obtain ⟨i,hi,hl⟩ := (hq.and (fresh floor)).exists
      obtain ⟨xs,t,hxs,hs,hp',hq'⟩ := ih _ _ hp hi (f i)
      exact ⟨(.second,f i)::xs,t,congrArg _ hxs,consStep _ hl _ _ hs,hp',hq'⟩
    | both =>
      change ∀ᶠ i in atTop, Allocate f (headerCount false rs) (fun m => P (f i :: m)) at hp
      change ∀ᶠ i in atTop, Allocate f (headerCount true rs) (fun m => Q (f i :: m)) at hq
      obtain ⟨i,hi,hi',hl⟩ := (hp.and (hq.and (fresh floor))).exists
      obtain ⟨xs,t,hxs,hs,hp',hq'⟩ := ih _ _ hi hi' (f i)
      exact ⟨(.both,f i)::xs,t,congrArg _ hxs,consStep _ hl _ _ hs,hp',hq'⟩

theorem synchronizeNodes {A : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (plan : List HeaderReader) (t u : Bool → Script A)
    (L R : Script (Word A) → ℕ → Prop)
    (stepL : ∀ t last, L (.builder t) last → ∀ᶠ i in atTop, L (t (f i)) (f i))
    (stepR : ∀ t last, R (.builder t) last → ∀ᶠ i in atTop, R (t (f i)) (f i))
    (a b floor : ℕ) (hl : L (node (headerCount false plan) t) a)
    (hr : R (node (headerCount true plan) u) b) :
    ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ), xs.map Prod.fst = plan ∧
      (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
      L (nodeBody t (headerIndices false xs) total) total ∧
      R (nodeBody u (headerIndices true xs) total) total := by
  exact mergeAllocations _ hf _ _ _ (allocateIndices _ L stepL _ (nodeBody t) a hl)
    (allocateIndices _ R stepR _ (nodeBody u) b hr) floor

theorem synchronizePlain {A B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Script A) (hp : Plain p) (k : A → Script B) (l : A → Script C)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (stepL : ∀ t last, L (.builder t) last → ∀ᶠ i in atTop, L (t (f i)) (f i))
    (stepR : ∀ t last, R (.builder t) last → ∀ᶠ i in atTop, R (t (f i)) (f i))
    (a b floor : ℕ) (hl : L (p.bind k) a) (hr : R (p.bind l) b) :
    ∃ (x : A) (last : Option ℕ), (∀ v ∈ last, floor < v) ∧
      L (k x) (last.getD a) ∧ R (l x) (last.getD b) := by
  induction p generalizing a b floor with
  | done x => exact ⟨x,none,by simp,hl,hr⟩
  | architect | cut => exact hp.elim
  | builder t ih =>
    have fresh : ∀ᶠ i in atTop, floor < f i :=
      (eventually_gt_atTop floor).mono fun i hi => hi.trans_le (hf.id_le i)
    obtain ⟨i,hi,hi',hv⟩ := ((stepL _ a hl).and ((stepR _ b hr).and fresh)).exists
    obtain ⟨x,opt,hs,hx,hx'⟩ := ih (f i) (hp _) (f i) (f i) (f i) hi hi'
    cases opt with
    | none => exact ⟨x,some (f i),by simpa using hv,hx,hx'⟩
    | some v =>
      have bound := hv.trans (hs v rfl)
      exact ⟨x,some v,by simpa using bound,hx,hx'⟩

def childRun {A V B : Type} (child : ℕ → Script A) (n i : ℕ)
    (assemble : Tuple A n → V) (resume : V → Script B) : Script B :=
  (children child n i).bind fun xs => resume (assemble xs)

private theorem childRunSucc {A V B : Type} (child : ℕ → Script A) (n i : ℕ)
    (assemble : Tuple A (n+1) → V) (resume : V → Script B) :
    childRun child (n+1) i assemble resume =
      (child i).bind fun x => childRun child n (i+1)
        (fun xs => assemble (toLex (x,xs))) resume := by
  simp only [childRun,children,bindAssocScript,Script.bind]

theorem playChildPrefix {A V B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (hL : BuilderStep f L) (hR : BuilderStep f R)
    (p q : ℕ → Script A) (n i mark : ℕ) (lo : i ≤ mark) (hi : mark ≤ i+n)
    (plain : ∀ j, i ≤ j → j < mark → Plain (p j) ∧ p j = q j)
    (assemble : Tuple A n → V) (u : V → Script B) (v : V → Script C)
    (a b floor : ℕ) (hl : L (childRun p n i assemble u) a)
    (hr : R (childRun q n i assemble v) b) :
    ∃ (m : ℕ) (put : Tuple A m → V) (last : Option ℕ),
      mark + m = i+n ∧ (∀ z ∈ last, floor < z) ∧
      L (childRun p m mark put u) (last.getD a) ∧
      R (childRun q m mark put v) (last.getD b) := by
  induction n generalizing i a b floor with
  | zero =>
    have he : mark = i := by omega
    subst mark
    exact ⟨0,assemble,none,rfl,by simp,hl,hr⟩
  | succ n ih =>
    by_cases he : i = mark
    · subst mark
      exact ⟨n+1,assemble,none,rfl,by simp,hl,hr⟩
    obtain ⟨hp,eq⟩ := plain i le_rfl (by omega)
    rw [childRunSucc] at hl hr
    rw [← eq] at hr
    obtain ⟨x,opt,hs,h₁,h₂⟩ := synchronizePlain f hf (p i) hp _ _ L R hL hR a b floor hl hr
    obtain ⟨m,put,next,hm,hs',h₃,h₄⟩ := ih (i+1) (by omega) (by omega)
      (fun j hj => plain j (by omega)) (fun xs => assemble (toLex (x,xs)))
      (opt.getD a) (opt.getD b) (opt.getD floor) h₁ h₂
    refine ⟨m,put,next.or opt,by omega,?_,?_,?_⟩
    · cases next with
      | none => exact hs
      | some z =>
        have H := hs' z rfl
        cases opt with
        | none => simpa using H
        | some t => simpa using Nat.lt_trans (hs t rfl) H
    · cases next <;> exact h₃
    · cases next <;> exact h₄

private theorem headerMemValues (b : Bool) (xs : List (HeaderReader × ℕ)) :
    ∀ j ∈ headerIndices b xs, j ∈ xs.map Prod.snd := by
  intro j hj
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
  exact List.mem_map.mpr ⟨p,(List.mem_filter.mp hp).1,rfl⟩

structure NodeCursor (A V : Type) (plan : List HeaderReader) where
  start : ℕ
  len : ℕ
  put : Tuple A len → V
  marks : List (HeaderReader × ℕ)
  roles : marks.map Prod.fst = plan
  lower : ∀ j ∈ marks.map Prod.snd, start ≤ j
  ordered : (marks.map Prod.snd ++ [start+len]).Pairwise (· < ·)

def NodeCursor.run {A V B : Type} {plan : List HeaderReader} (c : NodeCursor A V plan)
    (side : Bool) (child : Bool → Script A) (k : V → Script B) : Script B :=
  childRun (fun j => child (decide (j ∈ headerIndices side c.marks))) c.len c.start c.put k

private theorem childrenCongrFrom {A : Type} (p q : ℕ → Script A)
    (n i : ℕ) (he : ∀ j, i ≤ j → p j = q j) : children p n i = children q n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [children,he i le_rfl,ih (i+1) (fun j hj => he j (by omega))]

private theorem headerTailMem (head : HeaderReader) (idx j : ℕ) (xs : List (HeaderReader × ℕ))
    (b : Bool) (hne : j ≠ idx) :
    j ∈ headerIndices b ((head,idx)::xs) ↔ j ∈ headerIndices b xs := by
  cases h : head.reads b <;> simp [headerIndices,h,hne]

private theorem headerHeadTest (rd : HeaderReader) (idx : ℕ) (xs : List (HeaderReader × ℕ))
    (b : Bool) (h : idx ∉ xs.map Prod.snd) :
    decide (idx ∈ headerIndices b ((rd,idx)::xs)) = rd.reads b := by
  cases e : rd.reads b with
  | false =>
    have he : headerIndices b ((rd,idx)::xs) = headerIndices b xs := by simp [headerIndices,e]
    simp [he,show idx ∉ headerIndices b xs from fun ht => h (headerMemValues b xs idx ht)]
  | true =>
    have he : headerIndices b ((rd,idx)::xs) = idx :: headerIndices b xs := by simp [headerIndices,e]
    simp [he]

theorem NodeCursor.split {A V B C : Type} {rd : HeaderReader} {rest : List HeaderReader}
    (c : NodeCursor A V (rd::rest)) (child : Bool → Script A) (plain : Plain (child false))
    (f : ℕ → ℕ) (hf : StrictMono f) (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (stepL : BuilderStep f L) (stepR : BuilderStep f R) (u : V → Script B) (v : V → Script C)
    (a b floor : ℕ) (hl : L (c.run false child u) a) (hr : R (c.run true child v) b) :
    ∃ (tail : NodeCursor A (A → V) rest) (opt : Option ℕ), (∀ z ∈ opt, floor < z) ∧
      L ((child (rd.reads false)).bind (fun x => tail.run false child (fun g => u (g x)))) (opt.getD a) ∧
      R ((child (rd.reads true)).bind (fun x => tail.run true child (fun g => v (g x)))) (opt.getD b) := by
  obtain ⟨i,len,put,marks,roles,lower,ordered⟩ := c
  cases marks with
  | nil => cases roles
  | cons pair marks =>
    obtain ⟨rd',idx⟩ := pair
    obtain ⟨rfl,tailRoles⟩ := List.cons.inj roles
    let xs := (rd',idx)::marks
    let p (b : Bool) (j : ℕ) := child (decide (j ∈ headerIndices b xs))
    have lo := lower idx List.mem_cons_self
    have above := (List.pairwise_cons.mp ordered).1
    have hi := above (i+len) (List.mem_append_right _ List.mem_cons_self)
    have gap (b : Bool) (j : ℕ) (hj : j < idx) : j ∉ headerIndices b xs := by
      intro h
      rcases List.mem_cons.mp (headerMemValues b _ _ h) with h | h
      · omega
      · exact hj.asymm (above _ (List.mem_append_left _ h))
    have fine (j : ℕ) (_ : i ≤ j) (hj : j < idx) : Plain (p false j) ∧ p false j = p true j := by
      simpa [p,gap false j hj,gap true j hj] using plain
    obtain ⟨n,put',opt,hn,hclock,hp,hq⟩ := playChildPrefix f hf L R stepL stepR
      (p false) (p true) len i idx lo hi.le fine put u v a b floor hl hr
    cases n with
    | zero => omega
    | succ n =>
      let tail : NodeCursor A (A → V) rest :=
        ⟨idx+1,n,(fun ys x => put' (toLex (x,ys))),marks,tailRoles,
          (fun j hj => above _ (List.mem_append_left _ hj)),by
            rw [show idx+1+n = i+len by omega]
            exact (List.pairwise_cons.mp ordered).2⟩
      have hd (b : Bool) : p b idx = child (rd'.reads b) := congrArg child
        (headerHeadTest rd' idx marks b (fun h => lt_irrefl _ (above _ (List.mem_append_left _ h))))
      have rem (b : Bool) : children (p b) n (idx+1) =
          children (fun j => child (decide (j ∈ headerIndices b marks))) n (idx+1) := by
        apply childrenCongrFrom
        intro j hj
        simp only [p,xs,headerTailMem rd' idx j marks b (by omega)]
      rw [childRunSucc,hd] at hp hq
      simp only [childRun,rem] at hp hq
      exact ⟨tail,opt,hclock,hp,hq⟩

private theorem plainBind {A B : Type} (p : Script A) (k : A → Script B)
    (hp : Plain p) (hk : ∀ x, Plain (k x)) : Plain (p.bind k) := by
  induction p with
  | done x => exact hk x
  | builder t ih => exact fun n => ih n (hp n)
  | cut | architect => exact hp.elim

private theorem plainChildren {A : Type} (c : ℕ → Script A) (n i : ℕ)
    (h : ∀ j ≥ i, Plain (c j)) : Plain (children c n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    exact plainBind _ _ (h i le_rfl) fun _ =>
      plainBind _ _ (ih _ (fun _ hj => h _ (by omega))) fun _ => trivial

theorem NodeCursor.finish {A V B C : Type} (c : NodeCursor A V [])
    (child : Bool → Script A) (plain : Plain (child false))
    (f : ℕ → ℕ) (hf : StrictMono f) (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop)
    (stepL : BuilderStep f L) (stepR : BuilderStep f R) (u : V → Script B) (v : V → Script C)
    (a b floor : ℕ) (hl : L (c.run false child u) a) (hr : R (c.run true child v) b) :
    ∃ (x : V) (opt : Option ℕ), (∀ z ∈ opt, floor < z) ∧ L (u x) (opt.getD a) ∧ R (v x) (opt.getD b) := by
  obtain ⟨i,n,put,marks,roles,_,_⟩ := c
  have empty : marks = [] := by simpa using roles
  subst marks
  let p := (children (fun _ => child false) n i).bind fun xs => done (put xs)
  have hp : Plain p := plainBind _ _ (plainChildren _ _ _ (fun _ _ => plain)) fun _ => trivial
  apply synchronizePlain f hf p hp u v L R stepL stepR a b floor
  · simpa [p,bindAssocScript,Script.bind,NodeCursor.run,childRun,headerIndices] using hl
  · simpa [p,bindAssocScript,Script.bind,NodeCursor.run,childRun,headerIndices] using hr

def NodeCursor.ofHeader {A : Type} (xs : List (HeaderReader × ℕ)) (total floor : ℕ)
    (h : (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·)) :
    NodeCursor A (Word A) (xs.map Prod.fst) where
  start := 1
  len := total
  put := fun ys => ⟨total,ys⟩
  marks := xs
  roles := rfl
  lower := fun j hj => (Nat.zero_le floor).trans_lt
    ((List.pairwise_cons.mp h).1 j (List.mem_append_left _ hj))
  ordered := by
    obtain ⟨ha,_,hu⟩ := List.pairwise_append.mp (List.pairwise_cons.mp h).2
    apply List.pairwise_append.mpr
    refine ⟨ha,by simp,?_⟩
    intro i hi j hj
    obtain rfl := List.mem_singleton.mp hj
    have := hu i hi total List.mem_cons_self
    omega

theorem NodeCursor.runOfHeader {A B : Type} (xs : List (HeaderReader × ℕ)) (total floor : ℕ)
    (h : (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·)) (b : Bool)
    (child : Bool → Script A) (k : Word A → Script B) :
    (NodeCursor.ofHeader xs total floor h).run b child k =
      (nodeBody child (headerIndices b xs) total).bind k := by
  simp only [NodeCursor.ofHeader,NodeCursor.run,childRun,nodeBody,bindAssocScript,Script.bind]
  rfl

/-- All four combinations of endpoint decorations on a shared cursor have
the original one-way unary transfer, when the terminal callbacks do. -/
theorem NodeCursor.transfer {d : ℕ} {V B : Type} {plan} (c : NodeCursor (Value d) V plan)
    (f : ℕ → ℕ) (a b : Bool) (k l : V → Script B)
    (next : ∀ x, W19FinishTransfer.Transfers f (k x) (l x)) :
    W19FinishTransfer.Transfers f (c.run a (sub d) k) (c.run b (sub d) l) :=
  sharedCursorTransfer f d c.len c.start c.put (headerIndices a c.marks) (headerIndices b c.marks) k l next

theorem runBind {A V B C : Type} {plan} (c : NodeCursor A V plan) (side : Bool)
    (child : Bool → Script A) (k : V → Script B) (l : B → Script C) :
    (c.run side child k).bind l = c.run side child (fun v => (k v).bind l) := by
  simp only [NodeCursor.run,childRun,bindAssocScript]

open W19MarkedCuts

private theorem splitRead {A B : Type} (p : Script A) (k : A → Script B)
    {s : List Event} {y : B} (h : Reads (p.bind k) s y) :
    ∃ x u v, Reads p u x ∧ Reads (k x) v y ∧ s = u ++ v := by
  induction p generalizing s with
  | done x => exact ⟨x,[],s,.done x,h,rfl⟩
  | architect t ih =>
    cases h with
    | architect h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih _ h
      exact ⟨x,_,v,.architect hu,hv,rfl⟩
  | builder t ih =>
    cases h with
    | builder h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih _ h
      exact ⟨x,_,v,.builder hu,hv,rfl⟩
  | cut p ih =>
    cases h with
    | cut h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih h
      exact ⟨x,_,v,.cut hu,hv,rfl⟩

private theorem separateSorted (u v : List Event)
    (h : (0 :: (u++v).filterMap Event.number).Pairwise (· < ·)) :
    (0 :: u.filterMap Event.number).Pairwise (· < ·) ∧
    (0 :: v.filterMap Event.number).Pairwise (· < ·) := by
  rw [List.filterMap_append] at h
  exact ⟨h.sublist ((List.sublist_append_left _ _).cons_cons 0),
    h.sublist ((List.sublist_append_right _ _).cons_cons 0)⟩


/-- There are no optional marks inside a known residual cursor: a
decorated cursor has no remaining mark on that side, or one fixed
in-range child whose completed trace must contain a cut. The selected
alternative does not depend on the already returned inner child value. -/
theorem NodeCursor.kind {d : ℕ} {V : Type} {pl} (c : NodeCursor (Value d) V pl) (b : Bool) :
    (∀ {Z : Type} (k : V → Script Z), (∀ x, Plain (k x)) → Plain (c.run b (sub d) k)) ∨
    (∀ {Z : Type} (k : V → Script Z), Mandatory (c.run b (sub d) k)) := by
  by_cases em : headerIndices b c.marks = []
  · left
    intro Z k good
    apply plainBind
    · apply plainChildren
      intro i _
      simpa [em] using subFalsePlain d
    · exact fun xs => good _
  · right
    intro Z k s x h hs
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil (l := headerIndices b c.marks) em
    have hm := headerMemValues b c.marks j hj
    have lo := c.lower j hm
    have hi := (List.pairwise_append.mp c.ordered).2.2 j hm (c.start+c.len) List.mem_cons_self
    let child (i : ℕ) := sub d (decide (i ∈ headerIndices b c.marks))
    have chosen : Mandatory (child j) := by
      rw [show child j = sub d true from congrArg (sub d) (decide_eq_true hj)]
      exact subTrueMandatory d
    obtain ⟨_,u,v,hr,_,rfl⟩ := splitRead (children child c.len c.start) _ h
    have pos := childHit child j chosen c.len c.start lo hi hr (separateSorted _ _ hs).1
    rw [List.count_append]
    omega

theorem bindKind {A B : Type} (p : Script A) (k : A → Script B)
    (hp : Plain p ∨ Mandatory p) (hk : (∀ x, Plain (k x)) ∨ (∀ x, Mandatory (k x))) :
    Plain (p.bind k) ∨ Mandatory (p.bind k) := by
  rcases hp with h|h
  · rcases hk with plain|req
    · exact Or.inl (plainBind p k h plain)
    · right
      intro s y hr ht
      obtain ⟨x,u,v,_,hv,rfl⟩ := splitRead p k hr
      have pos := req x hv (separateSorted _ _ ht).2
      rw [List.count_append]
      omega
  · right
    intro s y hr ht
    obtain ⟨_,u,v,hu,_,rfl⟩ := splitRead p k hr
    have pos := h hu (separateSorted _ _ ht).1
    rw [List.count_append]
    omega
end W19CausalCursor
