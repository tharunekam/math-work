import PlanarCoordinatesRows0
import PlanarCoordinatesRows1
import PlanarCoordinatesRows2
import PlanarCoordinatesRows3
import PlanarCoordinatesRows4
import PlanarCoordinatesRows5
import PlanarCoordinatesRows6
import PlanarCoordinatesRows7
import PlanarCoordinatesRows8
import PlanarCoordinatesRows9
import PlanarCoordinatesRows10
import PlanarCoordinatesRows11
import PlanarCoordinatesRows12
import PlanarCoordinatesRows13
import PlanarCoordinatesRows14
import PlanarCoordinatesRows15
import PlanarCoordinatesRows16
import PlanarCoordinatesRows17
import PlanarCoordinatesRows18
import PlanarCoordinatesRows19
import PlanarCoordinatesRows20
import PlanarCoordinatesRows21
import PlanarCoordinatesRows22
import PlanarCoordinatesRows23
namespace W386Planar

theorem x_strict (i : Model) {a b : Point} (hab : a < b) : x i a < x i b := by
  match i with
  | ⟨0, _⟩ => exact coordinateX0 a b hab
  | ⟨1, _⟩ => exact coordinateX1 a b hab
  | ⟨2, _⟩ => exact coordinateX2 a b hab
  | ⟨3, _⟩ => exact coordinateX3 a b hab
  | ⟨4, _⟩ => exact coordinateX4 a b hab
  | ⟨5, _⟩ => exact coordinateX5 a b hab
  | ⟨6, _⟩ => exact coordinateX6 a b hab
  | ⟨7, _⟩ => exact coordinateX7 a b hab
  | ⟨8, _⟩ => exact coordinateX8 a b hab
  | ⟨9, _⟩ => exact coordinateX9 a b hab
  | ⟨10, _⟩ => exact coordinateX10 a b hab
  | ⟨11, _⟩ => exact coordinateX11 a b hab
  | ⟨12, _⟩ => exact coordinateX12 a b hab
  | ⟨13, _⟩ => exact coordinateX13 a b hab
  | ⟨14, _⟩ => exact coordinateX14 a b hab
  | ⟨15, _⟩ => exact coordinateX15 a b hab
  | ⟨16, _⟩ => exact coordinateX16 a b hab
  | ⟨17, _⟩ => exact coordinateX17 a b hab
  | ⟨18, _⟩ => exact coordinateX18 a b hab
  | ⟨19, _⟩ => exact coordinateX19 a b hab
  | ⟨20, _⟩ => exact coordinateX20 a b hab
  | ⟨21, _⟩ => exact coordinateX21 a b hab
  | ⟨22, _⟩ => exact coordinateX22 a b hab
  | ⟨23, _⟩ => exact coordinateX23 a b hab
  | ⟨24, _⟩ => exact coordinateX24 a b hab
  | ⟨25, _⟩ => exact coordinateX25 a b hab
  | ⟨26, _⟩ => exact coordinateX26 a b hab
  | ⟨27, _⟩ => exact coordinateX27 a b hab
  | ⟨28, _⟩ => exact coordinateX28 a b hab
  | ⟨29, _⟩ => exact coordinateX29 a b hab
  | ⟨30, _⟩ => exact coordinateX30 a b hab
  | ⟨31, _⟩ => exact coordinateX31 a b hab
  | ⟨32, _⟩ => exact coordinateX32 a b hab
  | ⟨33, _⟩ => exact coordinateX33 a b hab
  | ⟨34, _⟩ => exact coordinateX34 a b hab
  | ⟨35, _⟩ => exact coordinateX35 a b hab
  | ⟨36, _⟩ => exact coordinateX36 a b hab
  | ⟨37, _⟩ => exact coordinateX37 a b hab
  | ⟨38, _⟩ => exact coordinateX38 a b hab
  | ⟨39, _⟩ => exact coordinateX39 a b hab
  | ⟨40, _⟩ => exact coordinateX40 a b hab
  | ⟨41, _⟩ => exact coordinateX41 a b hab
  | ⟨42, _⟩ => exact coordinateX42 a b hab
  | ⟨43, _⟩ => exact coordinateX43 a b hab
  | ⟨44, _⟩ => exact coordinateX44 a b hab
  | ⟨45, _⟩ => exact coordinateX45 a b hab
  | ⟨46, _⟩ => exact coordinateX46 a b hab
  | ⟨47, _⟩ => exact coordinateX47 a b hab
  | ⟨n+48,h⟩ => omega

theorem coordinateSigns (i : Model) : CoordinateSigns i := by
  match i with
  | ⟨0, _⟩ => exact coordinateSigns0
  | ⟨1, _⟩ => exact coordinateSigns1
  | ⟨2, _⟩ => exact coordinateSigns2
  | ⟨3, _⟩ => exact coordinateSigns3
  | ⟨4, _⟩ => exact coordinateSigns4
  | ⟨5, _⟩ => exact coordinateSigns5
  | ⟨6, _⟩ => exact coordinateSigns6
  | ⟨7, _⟩ => exact coordinateSigns7
  | ⟨8, _⟩ => exact coordinateSigns8
  | ⟨9, _⟩ => exact coordinateSigns9
  | ⟨10, _⟩ => exact coordinateSigns10
  | ⟨11, _⟩ => exact coordinateSigns11
  | ⟨12, _⟩ => exact coordinateSigns12
  | ⟨13, _⟩ => exact coordinateSigns13
  | ⟨14, _⟩ => exact coordinateSigns14
  | ⟨15, _⟩ => exact coordinateSigns15
  | ⟨16, _⟩ => exact coordinateSigns16
  | ⟨17, _⟩ => exact coordinateSigns17
  | ⟨18, _⟩ => exact coordinateSigns18
  | ⟨19, _⟩ => exact coordinateSigns19
  | ⟨20, _⟩ => exact coordinateSigns20
  | ⟨21, _⟩ => exact coordinateSigns21
  | ⟨22, _⟩ => exact coordinateSigns22
  | ⟨23, _⟩ => exact coordinateSigns23
  | ⟨24, _⟩ => exact coordinateSigns24
  | ⟨25, _⟩ => exact coordinateSigns25
  | ⟨26, _⟩ => exact coordinateSigns26
  | ⟨27, _⟩ => exact coordinateSigns27
  | ⟨28, _⟩ => exact coordinateSigns28
  | ⟨29, _⟩ => exact coordinateSigns29
  | ⟨30, _⟩ => exact coordinateSigns30
  | ⟨31, _⟩ => exact coordinateSigns31
  | ⟨32, _⟩ => exact coordinateSigns32
  | ⟨33, _⟩ => exact coordinateSigns33
  | ⟨34, _⟩ => exact coordinateSigns34
  | ⟨35, _⟩ => exact coordinateSigns35
  | ⟨36, _⟩ => exact coordinateSigns36
  | ⟨37, _⟩ => exact coordinateSigns37
  | ⟨38, _⟩ => exact coordinateSigns38
  | ⟨39, _⟩ => exact coordinateSigns39
  | ⟨40, _⟩ => exact coordinateSigns40
  | ⟨41, _⟩ => exact coordinateSigns41
  | ⟨42, _⟩ => exact coordinateSigns42
  | ⟨43, _⟩ => exact coordinateSigns43
  | ⟨44, _⟩ => exact coordinateSigns44
  | ⟨45, _⟩ => exact coordinateSigns45
  | ⟨46, _⟩ => exact coordinateSigns46
  | ⟨47, _⟩ => exact coordinateSigns47
  | ⟨n+48,h⟩ => omega

theorem area_ne_zero (i : Model) {a b c : Point} (hab : a < b) (hbc : b < c) :
    area i a b c ≠ 0 :=
  (coordinateSigns i a b hab c hbc).1

theorem model_eq_orientation (i : Model) {a b c : Point} (hab : a < b) (hbc : b < c) :
    model i a b c = decide (0 < area i a b c) :=
  (coordinateSigns i a b hab c hbc).2

end W386Planar
