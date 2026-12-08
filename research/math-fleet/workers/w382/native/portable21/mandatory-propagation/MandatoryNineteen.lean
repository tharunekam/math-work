import ImplicitNineteen
import MandatoryPropagation

namespace Erdos142Interval90.MandatoryNineteen
open FourTermInterval FourTermInterval.GroupedMask
open Erdos142Interval90.MandatoryCapacity Erdos142Interval90.PhysicalDecision
open Erdos142Interval90.ImplicitTwelve (Supports permitted supported pivot)
open Erdos142Interval90.IncrementalTwelve (History fromWord fromWord_valid)

/-- The original H1 three-partition physical test fits the generic forced-site interface unchanged. -/
theorem sound {cap : Nat → Nat} (oracle : Oracle 23 cap) : Sound 19 (ImplicitNineteen.packs cap) := by
  intro s board free support yes
  have empty : Known s 0 := by intro i bit; simp at bit
  exact ImplicitNineteen.checked oracle free 0 0 board IncrementalTwelve.empty empty support
    (IncrementalTwelve.valid_empty s) yes

/-- A candidate site is used only after deletion has passed the original three-partition test. -/
def candidates (on board : Nat) := ((2^90-1) ^^^ (2^45-1)) &&& (board ^^^ (board &&& on))

def verified (cap : Nat → Nat) (suggest : Nat → Nat → Nat) (on board : Nat) :=
  certify (ImplicitNineteen.packs cap) board (suggest on board &&& candidates on board) 45

theorem forced {cap : Nat → Nat} (oracle : Oracle 23 cap) (suggest : Nat → Nat → Nat)
    {s : Nat → Bool} {on board : Nat} (free : Free s 90) (support : Supports s board)
    (counter : 19 < count s 45 45) : Known s (verified cap suggest on board) :=
  certified (sound oracle) free support counter _ _ (by decide)

/-- The next check receives an ordinary valid incremental history for the union of the original and compulsory sites. -/
theorem propagate {cap : Nat → Nat} (oracle : Oracle 23 cap) (suggest : Nat → Nat → Nat)
    {s : Nat → Bool} {on board : Nat} (free : Free s 90) (held : Known s on) (support : Supports s board)
    (next : Nat → Nat → History → Bool)
    (continuation : ∀ known available h, Known s known → Supports s available →
      IncrementalTwelve.Valid h s → next known available h=true → count s 45 45 ≤ 19)
    (ok : step (fun known available=>next known available (fromWord known 90))
      on board (verified cap suggest on board)=true) : count s 45 45 ≤ 19 :=
  step_sound free held support (forced oracle suggest free support)
    (fun known available valid allowed yes =>
      continuation known available (fromWord known 90) valid allowed (fromWord_valid valid 90) yes) ok

#print axioms propagate
end Erdos142Interval90.MandatoryNineteen
