prelude
import Init.Data.List.Basic
import Init.Data.Nat.Div.Basic
import Init.Tactics
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 0
namespace MO460505.CompactSections

def unpack (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, word => word % base :: unpack base n (word / base)

def linePoints (key : Nat) : List Nat :=
  [key / 65536, (key / 256) % 256, key % 256]

def goodLine (points : List Nat) (key : Nat) : Bool :=
  let a := key / 65536
  let b := (key / 256) % 256
  let c := key % 256
  a < b && b < c && c < 133 && points.contains a && points.contains b && points.contains c

def coversPair (lines : List Nat) (a b : Nat) : Bool :=
  a == b || lines.any (fun key => (linePoints key).contains a && (linePoints key).contains b)

def unique : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && unique xs

def closed (pointWord lineWord : Nat) : Bool :=
  let points := unpack 256 13 pointWord
  let lines := unpack 16777216 26 lineWord
  points.all (fun x => x < 133) &&
    unique points && lines.all (goodLine points) &&
    points.all (fun a => points.all (fun b => coversPair lines a b))

def points0 : Nat := 0x19171513110f0d0b0907050301
def lines0 : Nat := 0x1113190f11170d0f150b0f190b0d13091519090d17090b11071317070b1507090f05171905111505091305070d031517030f13030d1903071103050b011315010d11010b1701071901050f010309
theorem system0 : closed points0 lines0 = true := by decide +kernel
#print axioms system0

def points1 : Nat := 0x1a18161412100e0c0a08060402
def lines1 : Nat := 0x12141a1012180e10160c101a0c0e140a161a0a0e180a0c12081418080c16080a1006181a061216060a1406080e041618041014040e1a04081204060c021416020e12020c1802081a02061002040a
theorem system1 : closed points1 lines1 = true := by decide +kernel
#print axioms system1

def points2 : Nat := 0x33312f2d2b29272523211f1d1b
def lines2 : Nat := 0x2b2d33292b3127292f25293325272d232f3323273123252b212d3121252f2123291f31331f2b2f1f232d1f21271d2f311d292d1d27331d212b1d1f251b2d2f1b272b1b25311b21331b1f291b1d23
theorem system2 : closed points2 lines2 = true := by decide +kernel
#print axioms system2

def points3 : Nat := 0x3432302e2c2a28262422201e1c
def lines3 : Nat := 0x2c2e342a2c32282a30262a3426282e24303424283224262c222e3222263022242a203234202c3020242e2022281e30321e2a2e1e28341e222c1e20261c2e301c282c1c26321c22341c202a1c1e24
theorem system3 : closed points3 lines3 = true := by decide +kernel
#print axioms system3

def points4 : Nat := 0x4d4b49474543413f3d3b393735
def lines4 : Nat := 0x45474d43454b4143493f434d3f41473d494d3d414b3d3f453b474b3b3f493b3d43394b4d394549393d47393b4137494b37434737414d373b4537393f354749354145353f4b353b4d35394335373d
theorem system4 : closed points4 lines4 = true := by decide +kernel
#print axioms system4

def points5 : Nat := 0x4e4c4a48464442403e3c3a3836
def lines5 : Nat := 0x46484e44464c42444a40444e4042483e4a4e3e424c3e40463c484c3c404a3c3e443a4c4e3a464a3a3e483a3c42384a4c38444838424e383c46383a4036484a36424636404c363c4e363a4436383e
theorem system5 : closed points5 lines5 = true := by decide +kernel
#print axioms system5

def points6 : Nat := 0x676563615f5d5b59575553514f
def lines6 : Nat := 0x5f61675d5f655b5d63595d67595b61576367575b6557595f55616555596355575d536567535f6353576153555b516365515d61515b6751555f5153594f61634f5b5f4f59654f55674f535d4f5157
theorem system6 : closed points6 lines6 = true := by decide +kernel
#print axioms system6

def points7 : Nat := 0x68666462605e5c5a5856545250
def lines7 : Nat := 0x6062685e60665c5e645a5e685a5c62586468585c66585a60566266565a6456585e54666854606454586254565c526466525e62525c6852566052545a506264505c60505a6650566850545e505258
theorem system7 : closed points7 lines7 = true := by decide +kernel
#print axioms system7

def sectionPointLists : List (List Nat) := [unpack 256 13 points0, unpack 256 13 points1, unpack 256 13 points2, unpack 256 13 points3, unpack 256 13 points4, unpack 256 13 points5, unpack 256 13 points6, unpack 256 13 points7]

def disjoint : List (List Nat) → Bool
  | [] => true
  | set :: rest => rest.all (fun other => set.all (fun p => !(other.contains p))) && disjoint rest

theorem distinctSections : sectionPointLists.length = 8 ∧ disjoint sectionPointLists = true := by decide +kernel
#print axioms distinctSections
end MO460505.CompactSections
