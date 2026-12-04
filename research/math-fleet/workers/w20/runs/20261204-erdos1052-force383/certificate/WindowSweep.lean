import Mathlib

/- Executable simultaneous terminal-window search and its generic finite
   completeness theorem. Requires CertificateCore, Engine, Linear, the
   direct-cap price definitions, and WindowParentCheck. -/

namespace FleetCertificate

/-- The skip arm is always present. The take arm only exists when the
    current row is affordable. A malformed emitted child rejects the whole
    parent; a pruned subset contributes no children. -/
def windowSweep {ρ σ β : Type*}
    (prune : List ρ → σ → Bool) (take : ρ → σ → Option σ)
    (finish : σ → Option (List β)) : List ρ → σ → Option (List β)
  | [], acc => if prune [] acc then some [] else finish acc
  | r :: rs, acc =>
    if prune (r :: rs) acc then some [] else
      match windowSweep prune take finish rs acc with
      | none => none
      | some left =>
        match take r acc with
        | none => some left
        | some next =>
          (windowSweep prune take finish rs next).map (fun right => left ++ right)

/-- Every feasible completion follows an actual arm and reaches a certified
    output. The concrete invariant may depend on the as-yet unprocessed rows. -/
theorem windowSweep_complete {ρ σ β : Type*}
    (prune : List ρ → σ → Bool) (take : ρ → σ → Option σ)
    (finish : σ → Option (List β)) (feasible : List ρ → σ → Prop) (goal : β → Prop)
    (keep : ∀ rs acc, feasible rs acc → prune rs acc = false)
    (step : ∀ r rs acc, feasible (r :: rs) acc →
      feasible rs acc ∨ ∃ next, take r acc = some next ∧ feasible rs next)
    (emit : ∀ acc bs, feasible [] acc → finish acc = some bs → ∃ b ∈ bs, goal b) :
    ∀ rs acc bs, feasible rs acc → windowSweep prune take finish rs acc = some bs →
      ∃ b ∈ bs, goal b := by
  intro rows
  induction rows with
  | nil =>
    intro acc bs valid accepted
    exact emit acc bs valid (by simpa [windowSweep,keep [] acc valid] using accepted)
  | cons r rs ih =>
    intro acc bs valid accepted
    have live := keep (r :: rs) acc valid
    cases l : windowSweep prune take finish rs acc with
    | none => simp [windowSweep,live,l] at accepted
    | some left =>
      cases t : take r acc with
      | none =>
        have eq : left = bs := by simpa [windowSweep,live,l,t] using accepted
        subst bs
        rcases step r rs acc valid with skip | ⟨other,take_other,_⟩
        · exact ih acc left skip l
        · simp [t] at take_other
      | some next =>
        cases h : windowSweep prune take finish rs next with
        | none => simp [windowSweep,live,l,t,h] at accepted
        | some right =>
          have eq : left ++ right = bs := by simpa [windowSweep,live,l,t,h] using accepted
          subst bs
          rcases step r rs acc valid with skip | ⟨other,take_other,next_valid⟩
          · obtain ⟨b,hb,hg⟩ := ih acc left skip l
            exact ⟨b,List.mem_append.mpr (Or.inl hb),hg⟩
          · have same : next = other := Option.some.inj (t.symm.trans take_other)
            subst other
            obtain ⟨b,hb,hg⟩ := ih next right next_valid h
            exact ⟨b,List.mem_append.mpr (Or.inr hb),hg⟩

structure WindowRow where
  choice : Choice
  gain : ℚ
  suffix : ℚ
  deriving Repr

structure WindowAcc where
  remaining : ℕ
  selected : List ℕ
  dyadic : ℕ
  abundanceNum : ℕ
  abundanceDen : ℕ
  cap : ℚ
  deriving Repr

/-- The score affects only search order. Smaller values break exact ties in
    precisely the order used by the reference replay. -/
def windowBefore (a b : WindowRow) : Bool :=
  let x := max a.gain a.gain⁻¹
  let y := max b.gain b.gain⁻¹
  decide (y < x ∨ (x = y ∧ a.choice.value ≤ b.choice.value))

def windowInsert (a : WindowRow) : List WindowRow → List WindowRow
  | [] => [a]
  | b :: bs => if windowBefore a b then a :: b :: bs else b :: windowInsert a bs

def windowOrder : List WindowRow → List WindowRow
  | [] => []
  | a :: as => windowInsert a (windowOrder as)

def windowSuffixes : List WindowRow → ℚ × List WindowRow
  | [] => (1,[])
  | a :: as =>
    let next := windowSuffixes as
    let cap := max 1 a.gain * next.1
    (cap,{a with suffix := cap} :: next.2)

def windowTokenTake : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d,q :: qs =>
    if 1 < q ∧ d % q = 0 then q :: windowTokenTake (d / q) qs
    else windowTokenTake d qs

def windowMakeRow (price : ℕ → ℚ) (ps : List ℕ) (c : Choice) : WindowRow :=
  let r := c.value
  let cost := ((windowTokenTake c.oddPart ps).map price).prod
  let gain := (((r : ℚ) + 1) / r) * price r / cost
  ⟨c,gain,1⟩

def windowPrune (need : ℚ) (rows : List WindowRow) (acc : WindowAcc) : Bool :=
  let suffix := match rows with | [] => 1 | a :: _ => a.suffix
  decide (acc.cap * suffix < need)

def windowTake (row : WindowRow) (acc : WindowAcc) : Option WindowAcc :=
  let r := row.choice.value
  let d := row.choice.oddPart
  let lhs := acc.abundanceNum * r
  let rhs := acc.abundanceDen * (r+1)
  if acc.remaining % d = 0 ∧ rhs < lhs then
    some ⟨acc.remaining/d, r :: acc.selected, acc.dyadic + row.choice.dyadicExponent,
      lhs,rhs,acc.cap * row.gain⟩
  else none

def windowFinish (s : State) (T U : ℕ) (acc : WindowAcc) : Option (List State) :=
  if acc.selected.isEmpty && decide (U < T) then some [] else
    let spent := s.budget / acc.remaining
    let rest := removeCost spent s.tokens
    let v := s.exponent + acc.dyadic
    if 0 < acc.remaining ∧ spent * rest.prod = s.budget ∧
        rest.prod = acc.remaining ∧ v ≤ huge then
      some [⟨acc.selected ++ rest,v,T⟩]
    else none

/-- A proposed upper endpoint T is checked, independently of how a producer
    found it. All subsequent computations use finite naturals and rationals.
    The pricing and composite routines can be replaced by extensionally equal
    specializations after the generic proof has been established. -/
def windowChildren (composite : ℕ → Bool) (s : State) (T : ℕ) : Option (List State) :=
  if !stepGate s then none else
    let live := (rawChoices s).filter (choiceActive composite s)
    match live with
    | [] => some []
    | first :: rest =>
      let m := rest.foldl (fun v c => min v c.value) first.value
      let win := live.filter (fun c => decide (c.value < T))
      if !(decide (m < T ∧ T ≤ cutoff s + 1) &&
          (decide (T < 2*m) || windowParentChecks composite s T m)) then none else
        let tm := linearMinimum s.tokens
        let price := fun q => linearWeight (linearIncrement composite T tm) q
        let priced := win.map (windowMakeRow price s.tokens)
        let rows := (windowSuffixes (windowOrder priced)).2
        let cap := (s.tokens.map price).prod * ((roundedPure composite T : ℚ) / scale)
        if !(decide (win.map Choice.value).Nodup) then none else
          let init : WindowAcc := ⟨s.budget,[],0,9*s.budget,2^s.exponent,cap⟩
          windowSweep (windowPrune s.need) windowTake (windowFinish s T (cutoff s)) rows init

end FleetCertificate
