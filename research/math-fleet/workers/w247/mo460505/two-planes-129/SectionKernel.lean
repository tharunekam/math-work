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

def points0 : Nat := 0x79675b55473b2f29231b191507
def lines0 : Nat := 0x2f5b792f47552f3b6729556729475b235b6723557923293b1b67791b555b1b3b47193b5b192979192347191b2f154767153b7915292f151b23151955074779073b5507232f071b2907196707155b
theorem system0 : closed points0 lines0 = true := by decide +kernel
#print axioms system0

def points1 : Nat := 0x7a685c56483c302a241c1a1608
def lines1 : Nat := 0x305c7a304856303c682a56682a485c245c6824567a242a3c1c687a1c565c1c3c481a3c5c1a2a7a1a24481a1c30164868163c7a162a30161c24161a5608487a083c56082430081c2a081a6808165c
theorem system1 : closed points1 lines1 = true := by decide +kernel
#print axioms system1

def sectionPointLists : List (List Nat) := [unpack 256 13 points0, unpack 256 13 points1]

def disjoint : List (List Nat) → Bool
  | [] => true
  | set :: rest => rest.all (fun other => set.all (fun p => !(other.contains p))) && disjoint rest

theorem distinctSections : sectionPointLists.length = 2 ∧ disjoint sectionPointLists = true := by decide +kernel
#print axioms distinctSections
end MO460505.CompactSections
