import Mathlib

namespace W122.DPairChord

theorem chord_identities (u t e : ℤ) (he : e = 1 ∨ e = -1) :
    let S := u+2*t
    let P := t^2-1
    let w := 2*t*u+1
    let v := 4*t*(t*u+1)
    let c := u+v+2*e*w
    let y := (t*u+1)*(u+e*w)
    let z := (t*v-w)*(v+e*w)
    let d := v-u
    let h := (S+c)^2-4*(P+S*c)
    4*(z+y)^2=d^2*(4*P*c*(u+v)+(S+c)^2) ∧
    8*P*c*((y+e)*d+(z+y)*u)+(e*(S+c)*d-2*(z+y))*h=0 := by
  rcases he with h | h <;> subst e <;> dsimp <;> constructor <;> ring

end W122.DPairChord
