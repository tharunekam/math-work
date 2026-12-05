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

def points0 : Nat := 0x756f6b675f5b4f453735332101
def lines0 : Nat := 0x6b6f755b5f674f676f4f5f6b456775375b6f37454f35676b355f6f35455b353775335b6b334f7533456f33375f215f75214f5b21456b213767213335015b7501455f01376b01354f01336701216f
theorem system0 : closed points0 lines0 = true := by decide +kernel
#print axioms system0

def points1 : Nat := 0x76706c68605c50463836342202
def lines1 : Nat := 0x6c70765c606850687050606c466876385c7038465036686c36607036465c363876345c6c34507634467034386022607622505c22466c223868223436025c7602466002386c023650023468022270
theorem system1 : closed points1 lines1 = true := by decide +kernel
#print axioms system1

def sectionPointLists : List (List Nat) := [unpack 256 13 points0, unpack 256 13 points1]

def disjoint : List (List Nat) → Bool
  | [] => true
  | set :: rest => rest.all (fun other => set.all (fun p => !(other.contains p))) && disjoint rest

theorem distinctSections : sectionPointLists.length = 2 ∧ disjoint sectionPointLists = true := by decide +kernel
#print axioms distinctSections
end MO460505.CompactSections
