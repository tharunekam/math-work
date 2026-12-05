import SmallBank31
import ShardedCover
import Dual32

namespace FourTermInterval.AffineCover.Plateaus

theorem extend {w b : Nat} {bank : List (Nat × Nat)}
    (upper : Endpoint.Upper w b) (sound : BankSound bank) : BankSound ((w,b)::bank) := by
  intro n cap row
  rcases List.mem_cons.mp row with eq | later
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact upper
  · exact sound _ _ later

def bank32 := (32,18) :: SmallBank.rows31
theorem sound32 : BankSound bank32 :=
  extend (fun _ free => Dual32.upperBound free) SmallBank.sound31

theorem upper32 : Endpoint.Upper 32 18 := fun _ free => Dual32.upperBound free
theorem upper33 : Endpoint.Upper 33 19 := Endpoint.deletion upper32
theorem upper34 : Endpoint.Upper 34 20 := Endpoint.deletion upper33

end FourTermInterval.AffineCover.Plateaus
