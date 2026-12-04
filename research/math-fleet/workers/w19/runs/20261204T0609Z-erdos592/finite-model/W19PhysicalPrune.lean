/- SPDX-License-Identifier: Apache-2.0
Prune an arbitrary subset of the original marked leaves in every actual
finite-height physical root read. The bind, indices and child congruence
lemmas follow the accepted height-two proof by @aliuyar1234 at
618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19PhysicalLeafMask
namespace W19PhysicalPrune
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19MarkedCuts
  W19ControlShape W19PhysicalLeafMask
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

private theorem indicesOfRead (n : ℕ) {s : List Event} {m : List ℕ}
    (h : Reads (indices n) s m) : m.length = n ∧ s = m.map Event.builder := by
  induction n generalizing s m with
  | zero => cases h; exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases h with
    | builder h =>
      obtain ⟨m,u,v,hu,hv,rfl⟩ := splitRead (indices n) _ h
      cases hv
      obtain ⟨hk,rfl⟩ := ih hu
      simp [hk]

private theorem readsBind {A B : Type} {p : Script A} {k : A → Script B} {s t x y}
    (hs : Reads p s x) (ht : Reads (k x) t y) : Reads (p.bind k) (s ++ t) y := by
  induction hs with
  | done => exact ht
  | architect _ ih => exact .architect (ih ht)
  | builder _ ih => exact .builder (ih ht)
  | cut _ ih => exact .cut (ih ht)

private theorem readsIndices (m : List ℕ) : Reads (Script.indices m.length)
    (m.map Event.builder) m := by
  induction m with
  | nil => exact .done []
  | cons i m ih =>
    apply Reads.builder
    simpa using readsBind (k := fun rest => Script.done (i :: rest)) ih (.done _)

private theorem childrenCongrFrom {A : Type} (p q : ℕ → Script A)
    (n i : ℕ) (he : ∀ j, i ≤ j → p j = q j) : children p n i = children q n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [children,he i le_rfl,ih (i+1) (fun j hj => he j (by omega))]

private def bits (ms : List ℕ) (i : ℕ) : Bool := decide (i ∈ ms)

private def ChildPruning (d : ℕ) (k : ℕ → Bool) : Prop :=
  ∀ b s x, Reads (sub d b) s x → ∃ b' t, (b' = true → b = true) ∧
    Reads (sub d b') t x ∧ LeafMask k t s

private theorem pruneChildren (d : ℕ) (k : ℕ → Bool) (child : ChildPruning d k)
    (ms : List ℕ) (n i : ℕ) {s : List Event} {x : Tuple (Value d) n}
    (read : Reads (children (fun j => sub d (bits ms j)) n i) s x) :
    ∃ (js : List ℕ) (t : List Event), (∀ j ∈ js, i ≤ j ∧ j ∈ ms) ∧
      Reads (children (fun j => sub d (bits js j)) n i) t x ∧ LeafMask k t s := by
  induction n generalizing i s with
  | zero => cases read; exact ⟨[],[],by simp,.done _,.nil⟩
  | succ n ih =>
    obtain ⟨head,u,w,hu,hw,rfl⟩ := splitRead _ _ read
    obtain ⟨tail,v,z,hv,hz,rfl⟩ := splitRead (children _ n (i+1)) _ hw
    cases hz
    obtain ⟨b,a,old,ra,ma⟩ := child _ _ _ hu
    obtain ⟨js,t,loc,rt,mt⟩ := ih (i+1) hv
    let merged := if b then i :: js else js
    have late : i ∉ js := fun h => by have := (loc i h).1; omega
    have here : bits merged i = b := by cases b <;> simp [bits,merged,late]
    have rest : ∀ j, i+1 ≤ j → bits merged j = bits js j := by
      intro j hj
      have ne : j ≠ i := by omega
      cases b <;> simp [bits,merged,ne]
    have tailRead : Reads (children (fun j => sub d (bits merged j)) n (i+1)) t tail := by
      rw [childrenCongrFrom _ (fun j => sub d (bits js j)) _ _ (fun j hj => congrArg _ (rest j hj))]
      exact rt
    have headRead : Reads (sub d (bits merged i)) a head := here ▸ ra
    refine ⟨merged,a++t,?_,?_,?_⟩
    · intro j hj
      cases hb : b with
      | false =>
        have h := loc j (by simpa [merged,hb] using hj)
        exact ⟨by omega,h.2⟩
      | true =>
        rcases (show j=i ∨ j ∈ js by simpa [merged,hb] using hj) with rfl|h
        · exact ⟨le_rfl,of_decide_eq_true (old hb)⟩
        · exact ⟨by have := (loc j h).1; omega,(loc j h).2⟩
    · apply readsBind headRead
      simpa only [List.append_nil] using readsBind (k := fun xs => done (toLex (head,xs))) tailRead (.done _)
    · simpa only [List.append_nil] using ma.append mt

private theorem pruneNode (d : ℕ) (k : ℕ → Bool) (child : ChildPruning d k) (q : ℕ)
    {s : List Event} {x : Word (Value d)} (read : Reads (node q (sub d)) s x) :
    ∃ q' t, q' ≤ q ∧ Reads (node q' (sub d)) t x ∧ LeafMask k t s := by
  obtain ⟨ms,hdr,rest,hm,hb,rfl⟩ := splitRead (indices q) _ read
  obtain ⟨hlen,rfl⟩ := indicesOfRead _ hm
  cases hb with
  | @builder _ total tail _ hb =>
    obtain ⟨xs,u,z,hu,hz,rfl⟩ := splitRead (children _ total 1) _ hb
    cases hz
    obtain ⟨js,t,loc,rt,mt⟩ := pruneChildren d k child ms total 1 hu
    let chosen := ms.filter (fun j => bits js j)
    have sublist : chosen.Sublist ms := List.filter_sublist
    have eqv (j : ℕ) : bits chosen j = bits js j := by
      simp only [bits,chosen,List.mem_filter,decide_eq_true_eq]
      by_cases h : j ∈ js
      · simp [h,(loc j h).2]
      · simp [h]
    have rc : Reads (children (fun j => sub d (bits chosen j)) total 1) t xs := by
      rw [childrenCongrFrom _ (fun j => sub d (bits js j)) _ _ (fun j _ => congrArg _ (eqv j))]
      exact rt
    refine ⟨chosen.length,chosen.map Event.builder ++ .builder total :: t,hlen ▸ sublist.length_le,?_,?_⟩
    · apply readsBind (readsIndices chosen)
      apply Reads.builder
      simpa only [List.append_nil,bits] using
        readsBind (k := fun xs => done (Word.mk total xs)) rc (.done _)
    · simpa only [List.append_nil] using
        (maskIndices k sublist).append (LeafMask.builder total mt)

theorem subPrune (k : ℕ → Bool) (d : ℕ) (b : Bool) {s : List Event} {x : Value d}
    (read : Reads (sub d b) s x) :
    ∃ b' t, (b'=true → b=true) ∧ Reads (sub d b') t x ∧ LeafMask k t s := by
  induction d generalizing b s with
  | zero =>
    cases b with
    | false =>
      cases read with
      | builder h => cases h; exact ⟨false,_,id,.builder (.done _),.builder _ .nil⟩
    | true =>
      cases read with
      | builder h => cases h with
        | cut h =>
          cases h
          cases hk : k x with
          | false =>
            exact ⟨false,_,by simp,.builder (.done _),by simpa [hk] using LeafMask.leaf x (LeafMask.nil (keep:=k))⟩
          | true =>
            exact ⟨true,_,by simp,.builder (.cut (.done _)),by simpa [hk] using LeafMask.leaf x (LeafMask.nil (keep:=k))⟩
  | succ d ih =>
    have child : ChildPruning d k := fun b _ _ r => ih b r
    cases b with
    | false =>
      obtain ⟨q,t,le,r,m⟩ := pruneNode d k child 0 read
      have eq : q=0 := Nat.eq_zero_of_le_zero le
      subst q
      exact ⟨false,t,id,r,m⟩
    | true =>
      cases read with
      | @architect _ n tail _ h =>
        obtain ⟨q,t,le,r,m⟩ := pruneNode d k child (n+1) h
        cases q with
        | zero => exact ⟨false,t,by simp,r,.dropArchitect _ m⟩
        | succ q => exact ⟨true,_,by simp,.architect r,.architect (by omega) m⟩

/-- Keep exactly the chosen marked leaf values in a genuine root read. The root
still announces a quota when zero cuts survive. Every node retains its arity and
the complete endpoint, including all unmarked siblings and the final sentinel. -/
theorem rootPrune (k : ℕ → Bool) (d : ℕ) {s : List Event} {x : Value (d+1)}
    (read : Reads (root d) s x) :
    ∃ t, Reads (root d) t x ∧ LeafMask k t s := by
  cases read with
  | @architect _ n tail _ h =>
    obtain ⟨q,t,le,r,m⟩ := pruneNode d k (fun b _ _ r => subPrune k d b r) n h
    exact ⟨_,.architect r,.architect le m⟩

theorem rootPruneExact (k : ℕ → Bool) (d floor : ℕ) {s : List Event} {x : Value (d+1)}
    (rd : Reads (root d) s x) (clock : (floor :: s.filterMap Event.number).Pairwise (·<·)) :
    ∃ t, Reads (root d) t x ∧ LeafMask k t s ∧
      cutValuesFrom none t = (cutValuesFrom none s).filter k ∧
      (floor :: t.filterMap Event.number).Pairwise (·<·) := by
  obtain ⟨t,r,h⟩ := rootPrune k d rd
  exact ⟨t,r,h,h.cutValues none none,clock.sublist (h.numbers.cons_cons floor)⟩
end W19PhysicalPrune
