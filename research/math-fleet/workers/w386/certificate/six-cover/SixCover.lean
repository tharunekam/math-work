import SixMask2
import SixMask3
import SixMask4
import SixMask5
import SixMask6
import SixSound
import PlanarTransfer
import SixView0
import SixView1
import SixView2
import SixView3
import SixView4
import SixView5
namespace W386SixCover

private theorem viewChecks : Checks := ⟨pairOK,threeOK,fourOK,fiveOK,noNegativeSix⟩

private theorem checked (j : Model) : Checked j := by
  match j with
  | ⟨0,_⟩ => exact checked0
  | ⟨1,_⟩ => exact checked1
  | ⟨2,_⟩ => exact checked2
  | ⟨3,_⟩ => exact checked3
  | ⟨4,_⟩ => exact checked4
  | ⟨5,_⟩ => exact checked5
  | ⟨n+6,h⟩ => omega

private theorem growing : ∀ j : Model, ∀ a b : Point, a < b → X j a < X j b := by decide +kernel
private theorem capCertified : ∀ j : Model, W386Planar.NegativeFive (view j)
    (cap0 j) (cap1 j) (cap2 j) (cap3 j) (cap4 j) := by decide +kernel

theorem six_cover : ∀ k : Fin 3, ∀ d : Fin 16,
    ∃ j : Fin 6, W386Planar.FixedSigns (view j) k d := by decide +kernel

theorem view_properties (j : Fin 6) :
    (∀ a b : Point, a < b → X j a < X j b) ∧
    (∀ a b c : Point, a < b → b < c → W386Planar.det (X j) (Y j) a b c ≠ 0) ∧
    W386Planar.Packet (view j) ∧
    (∃ a b c d e, W386Planar.NegativeFive (view j) a b c d e) ∧ ¬ W386Planar.Outcome (view j) ∧
    ∀ q : Fin 6 → Point, (∀ a b, a < b → q a < q b) →
      ∃ a b c d : Fin 6, a < b ∧ b < c ∧ c < d ∧
        (W386Planar.StrictInterior (X j) (Y j) (q b) (q a) (q c) (q d) ∨
         W386Planar.StrictInterior (X j) (Y j) (q c) (q a) (q b) (q d)) := by
  have gp : ∀ a b c : Point, a < b → b < c → W386Planar.det (X j) (Y j) a b c ≠ 0 :=
    fun a b c ab bc => (checked j a b ab c bc).1
  have agree : W386Planar.Agree (model j) (view j) := fun a b c ab bc => (checked j a b ab c bc).2
  have pk := W386Planar.transferPacket agree (packet viewChecks j)
  have av := W386Planar.transferAvoids agree (avoids viewChecks j)
  exact ⟨growing j,gp,pk,⟨_,_,_,_,_,capCertified j⟩,av,W386Planar.sixHasInterior (X j) (Y j) gp pk av⟩
end W386SixCover
