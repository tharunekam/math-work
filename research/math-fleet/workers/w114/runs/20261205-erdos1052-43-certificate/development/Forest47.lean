import MathFleet.W114.StreamPrices47
import MathFleet.W114.PositiveCheck

/-! Check a mixed positive-three/zero-three subtree with previously proved subtree
roots as boundaries. Readers resume at the recorded cursor after a boundary. -/
open Finset

namespace MathFleet.W114.Forest47

open MathFleet.W114.Stream47
open MathFleet.W114.ZeroThree

structure Node where
  level : ℕ
  lower : ℕ
  threes : ℕ
  scale : ℕ
  factors : List ℕ
  deriving DecidableEq, BEq

abbrev Goal (n : Node) : Prop := Derives n.level n.lower n.threes n.scale n.factors.toFinset

structure ZeroCut where
  certified : Accepted
  after : Position

structure PositiveCut where
  root : Node
  proof : Goal root
  after : Position

private def zeroCuts (zs : List ZeroCut) := zs.map ZeroCut.certified

private def zeroJump (zs : List ZeroCut) (s : ZeroThree.State) (p : Position) : Position :=
  ((zs.find? (fun z => z.certified.state == s)).map ZeroCut.after).getD p

private def positiveJump (cuts : List PositiveCut) (s : Node) (p : Position) : Position :=
  ((cuts.find? (fun c => c.root == s)).map PositiveCut.after).getD p

def runZero (s : ZeroThree.State) (zs : List ZeroCut) (packet : Packet)
    (prior : ℕ) (p : Position) : Bool × Position :=
  checkPolicyWith true ((zeroCuts zs).map Accepted.state) (zeroPolicy packet) (zeroJump zs)
    s.1 s.2.1 s.2.2.1 s.2.2.2 prior p

theorem verifyZeroChunk (s : ZeroThree.State) (zs : List ZeroCut) (packet : Packet)
    (prior : ℕ) (p : Position) (ok : (runZero s zs packet prior p).1 = true) : StateValid s :=
  verifyOrderedChunk s (zeroCuts zs) (zeroPolicy packet) (zeroJump zs) prior p ok

private abbrev positivePrices (r : Charges) : PositiveCheck.Prices :=
  ⟨r.cutoff,r.horizon,r.exponent,r.denominator,r.rate,r.numerators⟩

def runMixed (zs : List ZeroCut) (ps : List PositiveCut) (packet : Packet) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → Position → Bool × Position
  | 0, _, _, _, _, _, p => (false,p)
  | l+1, b, c, D, xs, prior, p =>
    if c=0 then
      if xs.Nodup ∧ ∀ f ∈ xs, 1 < f ∧ f ≤ b then runZero (l+1,b,D,xs) zs packet prior p
      else (false,p)
    else if (Node.mk (l+1) b c D xs) ∈ ps.map PositiveCut.root then
      (true,positiveJump ps ⟨l+1,b,c,D,xs⟩ p)
    else if 2*(3^(c+1)*(∏ f ∈ xs.toFinset, f)) ≤ D then (true,p)
    else
      let (r,next) := row packet (l+1) b c D xs prior p
      let cs := PositiveCheck.children b c D xs r.cutoff
      if PositiveCheck.rowCheck b c D xs (positivePrices r) cs then
        checkChildren (fun t reader =>
          runMixed zs ps packet l t.1 t.2.1 t.2.2.1 t.2.2.2 r.cutoff reader) cs next
      else (false,next)

private theorem mixed_sound (zs : List ZeroCut) (ps : List PositiveCut) (packet : Packet) :
    ∀ l b c D xs prior p, (runMixed zs ps packet l b c D xs prior p).1 = true →
      Derives l b c D xs.toFinset := by
  intro l
  induction l with
  | zero => simp [runMixed]
  | succ l ih =>
    intro b c D xs prior p ok
    by_cases hz : c=0
    · subst c
      by_cases hx : xs.Nodup ∧ ∀ f ∈ xs, 1 < f ∧ f ≤ b
      · exact derive_of_valid hx.1 hx.2 (verifyZeroChunk (l+1,b,D,xs) zs packet prior p
          (by simpa [runMixed,hx] using ok))
      · simp [runMixed,hx] at ok
    by_cases hc : Node.mk (l+1) b c D xs ∈ ps.map PositiveCut.root
    · obtain ⟨cut, _, heq⟩ := List.mem_map.mp hc
      have h : Goal (Node.mk (l+1) b c D xs) := heq ▸ cut.proof
      exact h
    by_cases ht : 2*(3^(c+1)*(∏ f ∈ xs.toFinset, f)) ≤ D
    · exact derive_terminal ht
    cases hr : row packet (l+1) b c D xs prior p with
    | mk r next =>
      let cs := PositiveCheck.children b c D xs r.cutoff
      cases hj : PositiveCheck.rowCheck b c D xs (positivePrices r) cs with
      | false =>
        change PositiveCheck.rowCheck b c D xs (positivePrices r)
          (PositiveCheck.children b c D xs r.cutoff) = false at hj
        simp [runMixed,hz,hc,ht,hr,hj] at ok
      | true =>
        let run := fun (t : PositiveCheck.Child) (reader : Position) =>
          runMixed zs ps packet l t.1 t.2.1 t.2.2.1 t.2.2.2 r.cutoff reader
        have pass : (checkChildren run cs next).1 = true := by
          change PositiveCheck.rowCheck b c D xs (positivePrices r)
            (PositiveCheck.children b c D xs r.cutoff) = true at hj
          simpa [runMixed,hz,hc,ht,hr,hj,run,cs] using ok
        apply PositiveCheck.derive_of_checked hj
        exact checkChildren_sound (check := run)
          (P := fun t => Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset)
          (fun t reader yes => ih _ _ _ _ _ _ yes) _ _ pass

theorem verifyMixedChunk (s : Node) (zs : List ZeroCut) (ps : List PositiveCut)
    (packet : Packet) (prior : ℕ) (p : Position)
    (ok : (runMixed zs ps packet s.level s.lower s.threes s.scale s.factors prior p).1 = true) :
    Goal s :=
  mixed_sound zs ps packet _ _ _ _ _ _ _ ok

end MathFleet.W114.Forest47
