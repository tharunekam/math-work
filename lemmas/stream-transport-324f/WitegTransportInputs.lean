import PureNumericDefault
import Init.Data.String.Basic

namespace WitegInstructions
/-- Leaf fields append one dictionary phrase in little-endian base nine. -/
inductive CodeTree where
  | token (shift value : Nat)
  | branch (left right : CodeTree)

structure Reader where
  chars : List Char
  word : Nat
  remaining : Nat

def sixBits (c : Char) : Nat :=
  let x := c.toNat
  if x ≥ 97 then x-71 else if x ≥ 65 then x-65
  else if x ≥ 48 then x+4 else if x=43 then 62 else 63

def next : Reader → Option (Bool × Reader)
  | ⟨chars,v,k+1⟩ => some (v.testBit k, ⟨chars,v,k⟩)
  | ⟨[],_,0⟩ => none
  | ⟨c::cs,_,0⟩ =>
    let v := sixBits c
    some (v.testBit 5,⟨cs,v,5⟩)

def takeToken (r : Reader) : CodeTree → Option (Nat × Nat × Reader)
  | .token shift value => some (shift,value,r)
  | .branch left right => do
    let (bit,later) ← next r
    if bit then takeToken later right else takeToken later left

def read (book : CodeTree) (n : Nat) (input : String) : Option Nat :=
  let loop := Nat.rec (motive := fun _ => Reader → Option Nat) (fun _ => some 0)
    (fun _ go r => do
      let (shift,value,r') ← takeToken r book
      let tail ← go r'
      return value + shift*tail) n
  loop ⟨input.toList,0,0⟩
end WitegInstructions


namespace WitegInstructions
def book : CodeTree := (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.token 6561 4096) (.token 59049 43101)) (.branch (.branch (.branch (.token 22876792454961 20789937462853) (.token 1350851717672992089 824928145202695293)) (.token 387420489 4698405)) (.branch (.token 81 70) (.token 6561 4008)))) (.branch (.token 6561 4087) (.branch (.token 729 657) (.token 59049 42373)))) (.branch (.token 6561 3979) (.branch (.branch (.branch (.token 531441 387964) (.token 729 535)) (.token 6561 3277)) (.token 81 40)))) (.branch (.branch (.token 6561 0) (.branch (.branch (.branch (.token 59049 36865) (.token 729 364)) (.token 43046721 0)) (.branch (.branch (.token 531441 331057) (.token 4782969 1793611)) (.branch (.token 6561 5922) (.branch (.token 387420489 289723888) (.branch (.token 79766443076872509863361 48438500245335869782708) (.token 282429536481 211208714794))))))) (.branch (.branch (.branch (.token 6561 2440) (.token 6561 4060)) (.token 729 451)) (.branch (.token 4782969 2922652) (.branch (.branch (.token 59049 47188) (.token 531441 265719)) (.branch (.token 6561 73) (.token 59049 28702))))))) (.branch (.branch (.token 81 55) (.branch (.branch (.branch (.branch (.token 531441 70858) (.token 729 363)) (.branch (.token 531441 322345) (.token 729 414))) (.token 6561 4519)) (.branch (.branch (.token 6561 5635) (.branch (.token 59049 43426) (.token 6561 3007))) (.token 81 58)))) (.branch (.branch (.branch (.branch (.token 4782969 2921923) (.branch (.token 531441 447373) (.token 81 8))) (.token 81 37)) (.token 729 442)) (.branch (.token 6561 5518) (.branch (.branch (.branch (.token 531441 322552) (.token 9 2)) (.token 729 8)) (.token 59049 36811)))))) (.branch (.branch (.branch (.branch (.token 9 0) (.branch (.branch (.branch (.token 6561 3790) (.token 531441 324658)) (.token 729 576)) (.branch (.token 59049 36073) (.branch (.token 387420489 236756962) (.token 6561 6328))))) (.branch (.token 81 10) (.branch (.branch (.token 6561 4825) (.branch (.token 6561 4987) (.token 6561 4870))) (.token 81 59)))) (.branch (.branch (.branch (.token 81 69) (.branch (.token 6561 3250) (.branch (.branch (.token 58149737003040059690390169 53093123146365554928917773) (.token 147808829414345923316083210206383297601 90262803754212365688067376884756780399)) (.token 729 253)))) (.branch (.branch (.token 59049 43147) (.token 59049 29521)) (.branch (.token 59049 43102) (.token 59049 33615)))) (.branch (.branch (.token 729 495) (.branch (.branch (.token 6561 3772) (.token 4782969 2390482)) (.token 59049 36892))) (.token 59049 36082)))) (.branch (.branch (.branch (.branch (.branch (.token 729 361) (.branch (.token 387420489 236756953) (.branch (.token 282429536481 172581299740) (.branch (.token 523347633027360537213511521 477838108317289994360259965) (.token 43046721 26287453))))) (.branch (.token 531441 324739) (.branch (.token 81 62) (.token 4782969 2981701)))) (.token 729 90)) (.branch (.branch (.branch (.token 59049 29523) (.branch (.token 6561 4168) (.token 531441 450127))) (.branch (.branch (.token 531441 388243) (.token 6561 4528)) (.branch (.token 4782969 2726605) (.token 6561 4510)))) (.branch (.token 729 0) (.token 729 334)))) (.branch (.branch (.branch (.branch (.token 59049 50014) (.token 729 271)) (.branch (.branch (.token 4782969 2391211) (.token 531441 331300)) (.token 59049 36784))) (.branch (.branch (.branch (.token 729 445) (.branch (.token 205891132094649 125732075171878) (.token 531441 70867))) (.token 81 71)) (.branch (.branch (.token 6561 2460) (.token 77355401014542844188348446843727534965514746256921793516785161121 70628691439944066706144732460235022904304061099628170849077624364)) (.branch (.token 531441 0) (.token 531441 199270))))) (.branch (.branch (.token 6561 4464) (.branch (.branch (.token 59049 49663) (.token 59049 43345)) (.token 6561 874))) (.branch (.branch (.branch (.token 4782969 3519703) (.token 43046721 26304436)) (.branch (.token 59049 49662) (.token 81 60))) (.branch (.token 59049 7290) (.branch (.token 531441 388324) (.token 81 54))))))))) (.branch (.branch (.branch (.branch (.branch (.token 81 0) (.branch (.branch (.token 59049 21961) (.token 6561 4816)) (.token 729 658))) (.branch (.token 729 415) (.token 9 5))) (.branch (.branch (.branch (.token 6561 6247) (.token 6561 3735)) (.branch (.branch (.token 81 30) (.branch (.token 9 1) (.token 531441 6445))) (.token 81 50))) (.branch (.branch (.branch (.branch (.branch (.token 387420489 193709422) (.token 387420489 188329402)) (.branch (.token 59049 40537) (.token 729 631))) (.branch (.token 59049 43138) (.branch (.token 205891132094649 27455637398166) (.token 729 91)))) (.token 81 68)) (.branch (.branch (.token 81 39) (.branch (.branch (.token 6561 4090) (.token 59049 40510)) (.branch (.token 4782969 2981971) (.token 81 77)))) (.branch (.branch (.token 6561 3268) (.token 729 454)) (.token 6561 3279)))))) (.branch (.branch (.branch (.branch (.branch (.branch (.token 59049 43462) (.token 59049 50716)) (.token 531441 391078)) (.branch (.branch (.branch (.token 81 48) (.token 59049 36541)) (.token 59049 58735)) (.branch (.token 59049 8) (.token 6561 5716)))) (.branch (.token 729 694) (.branch (.branch (.branch (.token 6561 4501) (.token 531441 365644)) (.token 59049 29494)) (.token 729 703)))) (.branch (.branch (.branch (.branch (.token 729 536) (.token 531441 265690)) (.branch (.token 59049 35848) (.branch (.token 43046721 21523360) (.token 81 80)))) (.branch (.token 6561 3736) (.branch (.token 6561 4009) (.branch (.token 59049 29431) (.token 6561 5959))))) (.branch (.branch (.branch (.token 4782969 2383921) (.token 59049 40627)) (.branch (.branch (.token 59049 40591) (.token 4782969 2904778)) (.token 387420489 193643812))) (.token 729 622)))) (.branch (.branch (.token 729 496) (.branch (.branch (.branch (.branch (.token 531441 391159) (.token 729 500)) (.token 4782969 2391481)) (.branch (.token 531441 322633) (.branch (.token 81 61) (.token 59049 29251)))) (.token 59049 43453))) (.branch (.branch (.token 59049 35812) (.branch (.branch (.token 6561 5193) (.branch (.token 387420489 309604203) (.token 59049 7))) (.branch (.branch (.token 282429536481 171307710784) (.token 531441 381394)) (.token 4782969 2904049)))) (.branch (.token 6561 4906) (.token 729 577)))))) (.branch (.branch (.branch (.branch (.token 9 6) (.token 81 64)) (.branch (.branch (.branch (.branch (.token 531441 361639) (.branch (.token 59049 40708) (.token 729 584))) (.branch (.token 59049 22141) (.branch (.token 6561 4910) (.token 59049 34030)))) (.branch (.branch (.token 59049 35857) (.token 4782969 2391391)) (.branch (.token 81 63) (.token 6561 4828)))) (.branch (.branch (.branch (.branch (.token 6561 5248) (.token 4782969 2391373)) (.branch (.token 6561 3198) (.token 6561 4794))) (.token 59049 43372)) (.token 9 4)))) (.branch (.branch (.token 729 613) (.token 9 7)) (.branch (.token 6561 4789) (.branch (.branch (.branch (.token 729 503) (.token 6561 5599)) (.branch (.branch (.branch (.token 1350851717672992089 1010204735392447435) (.token 4782969 2922679)) (.token 531441 332029)) (.token 729 604))) (.branch (.token 6561 4099) (.token 6561 3280)))))) (.branch (.branch (.branch (.token 81 46) (.branch (.branch (.token 6561 4708) (.branch (.token 729 665) (.branch (.token 387420489 236737036) (.token 387420489 285124654)))) (.branch (.token 59049 44155) (.branch (.token 6561 4006) (.token 6561 4829))))) (.branch (.branch (.branch (.token 729 545) (.branch (.branch (.token 729 7) (.token 59049 29512)) (.token 9 3))) (.branch (.branch (.branch (.token 531441 264718) (.token 59049 28522)) (.branch (.token 6561 3189) (.token 6561 4465))) (.token 729 502))) (.token 729 532))) (.branch (.branch (.token 81 73) (.branch (.branch (.branch (.token 531441 302535) (.token 729 541)) (.branch (.branch (.token 3486784401 1307544130) (.token 531441 447013)) (.branch (.token 531441 322308) (.token 43046721 16142520)))) (.token 729 523))) (.branch (.branch (.branch (.token 81 7) (.branch (.token 531441 265708) (.branch (.token 6561 5648) (.token 81 67)))) (.token 81 49)) (.token 9 8)))))))
end WitegInstructions


namespace WitegPrintableRows
open WitegForest WitegInstructions WitegRejectedCover

def digit (c : Char) : Nat :=
  let n := c.toNat
  n - 33 - (if 34 < n then 1 else 0) - (if 92 < n then 1 else 0)

def next : Reader → Option (Bool × Reader)
  | ⟨cs,v,k+1⟩ => some (v.testBit k,⟨cs,v,k⟩)
  | ⟨a::b::cs,_,0⟩ =>
    let v := 91 * digit a + digit b
    some (v.testBit 12,⟨cs,v,12⟩)
  | _ => none

def token (r : Reader) : CodeTree → Option (Nat × Nat × Reader)
  | .token shift value => some (shift,value,r)
  | .branch l h => do
    let (bit,s) ← next r
    if bit then token s h else token s l

def read (tree : CodeTree) (n : Nat) (input : List Char) : Option Nat :=
  let loop := Nat.rec (motive := fun _ => Reader → Option Nat) (fun _ => some 0)
    (fun _ go r => do
      let (scale,value,s) ← token r tree
      let tail ← go s
      return value + scale * tail) n
  loop ⟨input,0,0⟩

def unpack (encoded : String) : Option (Nat × Nat) := do
  let a::b::c::tail := encoded.toList | none
  let header := 8281 * digit a + 91 * digit b + digit c
  let code ← read book (header / 128) tail
  return (header % 128,code)
end WitegPrintableRows

namespace WitegGuardedStream
open WitegForest WitegPrintableRows WitegRejectedCover

def test (mode : Mode) (w : Nat) (stream : String) : Bool :=
  match unpack stream with
  | none => false
  | some (cut,code) => WitegDyadicSingle.run WitegSingleExceptions.filter w 53 mode (2^cut) code

theorem single (mode : Mode) (w : Nat) (stream : String) (h : test mode w stream = true) :
    (searchMode w 53 mode).unresolved = 0 := by
  unfold test at h
  split at h
  · contradiction
  · exact WitegDyadicSingle.guarded_sound _ _ _ _ _ h

#print axioms single
end WitegGuardedStream

