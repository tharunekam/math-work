/-
Recover all marked numerical leaves, not administrative indices, by reading
only changes of owner in the merged physical preorder transcripts.
-/
import W19WeaveTokens
namespace W19RunDecoder
open W19GamePrediction W19PlainFinish W19CursorTransfer W19MarkedCuts W19PhysicalTrace W19WeaveTokens
abbrev Ticket := Bool × Token
abbrev Cell := Bool × ℕ

def visible (z : Ticket) : Option Cell := z.2.physical.map (fun n => (z.1,n))
def marked (z : Ticket) : Option Cell :=
  match z.2 with
  | .marked n => some (z.1,n)
  | _ => none

/-- A run boundary, excluding the final run belonging to this owner. -/
def boundary (p : Bool) (rest : List Cell) : Prop :=
  rest.head?.map Prod.fst = some (!p) ∧ p ∈ rest.map Prod.fst
instance (p : Bool) (rest : List Cell) : Decidable (boundary p rest) :=
  inferInstanceAs (Decidable (_ ∧ _))

def endpoints : List Cell → List Cell
  | [] => []
  | z::zs => if boundary z.1 zs then z::endpoints zs else endpoints zs

def fibre (p : Bool) (z : Ticket) : Option Token := if z.1=p then some z.2 else none

theorem TicketWeave.fibres {p xs ys us b} (h : TicketWeave p xs ys us b) :
    us.filterMap (fibre p) = xs ∧ us.filterMap (fibre (!p)) = ys := by
  induction h with
  | @finish p ys h => cases p <;> simp [fibre,List.filterMap_map,Function.comp_def]
  | @stay p xs ys us b t hh h ih => cases p <;> simp_all [fibre]
  | @pass p xs ys us b n h ih => cases p <;> simp_all [fibre]

private theorem tailEnds {t : Token} {xs : List Token} (h : EndsPlain (t::xs)) :
    xs=[] ∨ EndsPlain xs := by
  obtain ⟨pre,n,he⟩ := h
  cases pre with
  | nil => exact .inl (List.cons.inj he).2
  | cons z zs => exact .inr ⟨zs,n,(List.cons.inj he).2⟩

private theorem endSingleton {t : Token} (h : EndsPlain [t]) : ∃ n, t=.cell n := by
  obtain ⟨pre,n,he⟩ := h
  cases pre with
  | nil => exact ⟨n,(List.cons.inj he).1⟩
  | cons z zs => simpa using congrArg List.length (List.cons.inj he).2

private theorem endsVisible {xs : List Token} (h : EndsPlain xs) :
    ∃ n, Token.cell n ∈ xs := by
  obtain ⟨pre,n,rfl⟩ := h
  exact ⟨n,List.mem_append_right _ List.mem_cons_self⟩

private theorem fibreVisible {p : Bool} {us : List Ticket}
    (h : EndsPlain (us.filterMap (fibre p))) : p ∈ (us.filterMap visible).map Prod.fst := by
  obtain ⟨n,hn⟩ := endsVisible h
  obtain ⟨⟨q,t⟩,hz,eq⟩ := List.mem_filterMap.mp hn
  have hp : q=p := by by_contra ne; simp [fibre,ne] at eq
  subst q
  have ht : t = .cell n := by simpa [fibre] using eq
  subst t
  exact List.mem_map.mpr ⟨(p,n),List.mem_filterMap.mpr ⟨_,hz,rfl⟩,rfl⟩

private theorem constVisible (p : Bool) (xs : List Token) :
    ((xs.map (fun t => (p,t))).filterMap visible) = (xs.filterMap Token.physical).map (fun n => (p,n)) := by
  induction xs with
  | nil => rfl
  | cons t xs ih => cases t <;> simp [List.filterMap_cons,visible,Token.physical,ih]

private theorem constMarks (p : Bool) (xs : List Token)
    (hh : ∀ t ∈ xs, W19WeaveTokens.Token.isMarked t=false) :
    ((xs.map (fun t => (p,t))).filterMap marked) = [] := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have ht := hh t List.mem_cons_self
    have hr := ih (fun z hz => hh z (List.mem_cons_of_mem _ hz))
    cases t <;> simp_all [marked,W19WeaveTokens.Token.isMarked]

private theorem constEndpoints (p : Bool) (ns : List ℕ) :
    endpoints (ns.map (fun n => (p,n))) = [] := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have hb : ¬ boundary p (ns.map (fun n => (p,n))) := by
      cases ns <;> cases p <;> simp [boundary]
    simpa [endpoints,hb] using ih

private theorem firstVisible {p xs ys us b} (hw : TicketWeave p xs ys us b) (hh : EndsPlain xs) :
    ∃ n rest, us.filterMap visible = (p,n)::rest := by
  induction hw with
  | finish h => obtain ⟨pre,n,he⟩ := hh; simp at he
  | @pass p xs ys us b n h ih => exact ⟨n,_,rfl⟩
  | @stay p xs ys us b t hh' hw ih =>
    cases t with
    | cell n => exact ⟨n,_,rfl⟩
    | marked n => exact Bool.noConfusion hh'
    | arch n | index n =>
      rcases tailEnds hh with rfl|h
      · obtain ⟨_,he⟩ := endSingleton hh; contradiction
      · exact ih h

/-- No guess of hidden marked-index choices is needed. Looking only at
visible physical cells, the final point of each non-final owner run is
exactly the original tagged marked leaf and carries its numerical value. -/
theorem recoverMarks {p xs ys us b} (hw : TicketWeave p xs ys us b)
    (hx : xs=[] ∨ EndsPlain xs) (hy : EndsPlain ys) :
    endpoints (us.filterMap visible) = us.filterMap marked := by
  induction hw with
  | @finish p ys hh => rw [constVisible,constEndpoints,constMarks _ _ hh]
  | @pass p xs ys us b n hw ih =>
    have he : EndsPlain (.marked n :: xs) := hx.resolve_left (by simp)
    have tail : EndsPlain xs := (tailEnds he).resolve_left (by
      intro eq; subst xs; obtain ⟨_,bad⟩ := endSingleton he; contradiction)
    have r := ih (.inr hy) tail
    obtain ⟨m,rest,hrest⟩ := firstVisible hw hy
    have f2 : us.filterMap (fibre p) = xs := by simpa using (TicketWeave.fibres hw).2
    have occ := fibreVisible (p:=p) (us:=us) (f2.symm ▸ tail)
    have hb : boundary p (us.filterMap visible) := ⟨by simp [hrest],occ⟩
    change endpoints ((p,n)::us.filterMap visible) = (p,n)::us.filterMap marked
    simp [endpoints,hb,r]
  | @stay p xs ys us b t ht hw ih =>
    have he : EndsPlain (t::xs) := hx.resolve_left (by simp)
    have ht' := tailEnds he
    have r := ih ht' hy
    cases t with
    | arch n | index n => exact r
    | marked n => exact Bool.noConfusion ht
    | cell n =>
      have hb : ¬ boundary p (us.filterMap visible) := by
        rcases ht' with rfl|en
        · cases hw with
          | finish hh =>
            rw [constVisible]
            intro h
            obtain ⟨_,h⟩ := h
            obtain ⟨y,hy,ey⟩ := List.mem_map.mp h
            obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
            cases p <;> contradiction
        · obtain ⟨m,rest,eq⟩ := firstVisible hw en
          cases p <;> simp [boundary,eq]
      change endpoints ((p,n)::us.filterMap visible) = us.filterMap marked
      simp [endpoints,hb,r]

def sideValue (p : Bool) (z : Cell) : Option ℕ := if z.1=p then some z.2 else none

theorem ownerVisible (p : Bool) (us : List Ticket) :
    (us.filterMap visible).filterMap (sideValue p) = (us.filterMap (fibre p)).filterMap Token.physical := by
  induction us with
  | nil => rfl
  | cons z us ih =>
    obtain ⟨q,t⟩ := z
    cases p <;> cases q <;> cases t <;>
      simp [List.filterMap_cons,visible,sideValue,fibre,Token.physical,ih]

theorem visibleNumbers (us : List Ticket) :
    ((us.filterMap visible).map Prod.snd).Sublist ((us.map (fun z => W19WeaveTokens.Token.event z.2)).filterMap Event.number) := by
  induction us with
  | nil => exact .slnil
  | cons z us ih =>
    obtain ⟨p,t⟩ := z
    cases t with
    | arch n => exact ih
    | index n => exact ih.cons n
    | cell n | marked n => exact ih.cons_cons n

/-- Every completed real pair play has a single strictly increasing raw physical
stream. Its owner fibres are exactly the two visible vertex transcripts; its
nonfinal run endpoints recover the numerical marked cuts from the real Weave. -/
theorem actualPair {d e : ℕ} {x : Value (d+1)} {y : Value (e+1)}
    {l r s : List Event} {b : Bool} (hl : Reads (W19ControlShape.root d) l x)
    (hr : Reads (W19ControlShape.root e) r y) (hw : Weave true l r s b)
    (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ xs ys us, xs.flatMap Token.trace=l ∧ ys.flatMap Token.trace=r ∧
      TicketWeave true xs ys us b ∧ us.map (fun z => W19WeaveTokens.Token.event z.2)=s ∧
      (us.filterMap visible).filterMap (sideValue true)=transcript (d+1) x ∧
      (us.filterMap visible).filterMap (sideValue false)=transcript (e+1) y ∧
      (0 :: (us.filterMap visible).map Prod.snd).Pairwise (· < ·) ∧
      (∃ n rest, us.filterMap visible=(true,n)::rest) ∧
      endpoints (us.filterMap visible)=us.filterMap marked := by
  obtain ⟨xs,xt,xp,xe⟩ := rootPhysical d hl (hs.sublist (hw.localNumbers.1.cons_cons 0))
  obtain ⟨ys,yt,yp,ye⟩ := rootPhysical e hr (hs.sublist (hw.localNumbers.2.cons_cons 0))
  obtain ⟨us,uw,ut⟩ := liftTokens true xs ys (by simpa [At,xt,yt] using hw)
  refine ⟨xs,ys,us,xt,yt,uw,ut,?_,?_,?_,firstVisible uw xe,recoverMarks uw (.inr xe) ye⟩
  · rw [ownerVisible,(TicketWeave.fibres uw).1,xp]
  · have hf : us.filterMap (fibre false) = ys := (TicketWeave.fibres uw).2
    rw [ownerVisible,hf,yp]
  · exact hs.sublist ((ut ▸ visibleNumbers us).cons_cons 0)

end W19RunDecoder
