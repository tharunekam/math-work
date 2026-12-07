prelude
import WhiteWallCount

namespace Rule30NearArrivals
open Rule30SharpFlipTransfer (Orbit Law)
open Rule30WhiteWall (white)
open Rule30WindowRecovery (white_front white_latch)
open Rule30EasternBoundary (even_black)

/-- If the nearest initially black site on the east of a white column is m
places away, its arrival latches a black boundary and forces many terminal
black sites on a specified parity class. -/
theorem charge (x : Orbit) (law : Law x) (a h m j : Nat) (z : Int)
    (mpos : 0<m) (budget : m+9*j≤h+1) (reached : m≤h)
    (held : white x a h z) (blank : ∀i,i<m → x a (z+(i:Int))=false)
    (on : x a (z+(m:Int))=true) : x (a+h) (z+1+((2*j:Nat):Int))=true := by
  let u := m-1
  have us : u<h := by dsimp [u]; omega
  have hit := (white_front x law a m z blank on (fun i hi=>held i (by omega)) u
    (by dsimp [u];omega)).2
  rw [show z+((m-u:Nat):Int)=z+1 by dsimp [u];omega] at hit
  have maintain (i : Nat) (hi : i≤h-u) : x (a+u+i) (z+1)=true := by
    apply white_latch x law (a+u) i z _ hit
    intro t ht
    rw [Nat.add_assoc]
    exact held _ (by omega)
  have seen:=even_black x law (a+u) j (h-u) (z+1) (by dsimp [u];omega) maintain
  rwa [show a+u+(h-u)=a+h by omega] at seen

/-- All arrivals able to charge a particular site via the first r/9 parity
steps belong to this single interval, whose total first-arrival count is ≤2. -/
theorem inverse_window (x : Orbit) (law : Law x) (a h r : Nat) (v : Int)
    (width : 2*(r/9)≤h/6) :
    Rule30WhiteWallCount.count x a h (v-1-((2*(r/9):Nat):Int)) (2*(r/9)+1)≤2 :=
  Rule30WhiteWallCount.block x law a h _ _ (by omega)

end Rule30NearArrivals
#print axioms Rule30NearArrivals.charge
#print axioms Rule30NearArrivals.inverse_window
