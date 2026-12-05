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

def points0 : Nat := 0x776d69635b4b4947372f29230f
def lines0 : Nat := 0x5b63774b6977496d7747636d474969375b69374b632f4b5b2f49632f47772f376d294b6d29475b293749292f6923696d23495b23474b2337772329630f63690f5b6d0f494b0f37470f29770f232f
theorem system0 : closed points0 lines0 = true := by decide +kernel
#print axioms system0

def points1 : Nat := 0x786e6a645c4c4a4838302a2410
def lines1 : Nat := 0x5c64784c6a784a6e7848646e484a6a385c6a384c64304c5c304a6430487830386e2a4c6e2a485c2a384a2a306a246a6e244a5c24484c243878242a6410646a105c6e104a4c103848102a78102430
theorem system1 : closed points1 lines1 = true := by decide +kernel
#print axioms system1

def sectionPointLists : List (List Nat) := [unpack 256 13 points0, unpack 256 13 points1]

def disjoint : List (List Nat) → Bool
  | [] => true
  | set :: rest => rest.all (fun other => set.all (fun p => !(other.contains p))) && disjoint rest

theorem distinctSections : sectionPointLists.length = 2 ∧ disjoint sectionPointLists = true := by decide +kernel
#print axioms distinctSections
end MO460505.CompactSections
