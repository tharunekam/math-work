import WitegTransportInputs

namespace StreamDecodeBlocks324f
open WitegInstructions WitegPrintableRows

def run (tree : CodeTree) (n : Nat) : Reader → Option Nat :=
  Nat.rec (motive := fun _ => Reader → Option Nat) (fun _ => some 0)
    (fun _ go r => do
      let (scale,value,s) ← WitegPrintableRows.token r tree
      let tail ← go s
      return value + scale * tail) n

def chunk (tree : CodeTree) : Nat → Reader → Option (Nat × Nat × Reader)
  | 0,r => some (1,0,r)
  | k+1,r => do
    let (scale,v,s) ← WitegPrintableRows.token r tree
    let (a,b,t) ← chunk tree k s
    return (scale*a,v+scale*b,t)

theorem append (tree : CodeTree) {k n r s scale val tail}
    (hc : chunk tree k r = some (scale,val,s)) (ht : run tree n s = some tail) :
    run tree (k+n) r = some (val + scale*tail) := by
  induction k generalizing r s scale val with
  | zero =>
    simp [chunk] at hc
    rcases hc with ⟨rfl,rfl,rfl⟩
    simpa using ht
  | succ k ih =>
    cases first : WitegPrintableRows.token r tree with
    | none => simp [chunk,first] at hc
    | some t =>
      rcases t with ⟨a,b,r'⟩
      cases second : chunk tree k r' with
      | none => simp [chunk,first,second] at hc
      | some t =>
        rcases t with ⟨a',b',r''⟩
        simp [chunk,first,second] at hc
        obtain ⟨rfl,rfl,rfl⟩ := hc
        have later := ih second ht
        rw [Nat.succ_add]
        change (do
          let (sc,v,r0) ← WitegPrintableRows.token r tree
          let tail ← run tree (k+n) r0
          return v + sc * tail) = _
        simp [first,later,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem unpack (str : String) (a b c : Char) (chars : List Char) (cut n code : Nat)
    (hs : str.toList = a::b::c::chars)
    (hn : (8281 * digit a + 91 * digit b + digit c) / 128 = n)
    (hc : (8281 * digit a + 91 * digit b + digit c) % 128 = cut)
    (runOk : run book n ⟨chars,0,0⟩ = some code) :
    WitegPrintableRows.unpack str = some (cut,code) := by
  unfold WitegPrintableRows.unpack
  rw [hs]
  simp only [hn,hc]
  change (run book n ⟨chars,0,0⟩).bind (fun z => some (cut,z)) = _
  rw [runOk]
  rfl

end StreamDecodeBlocks324f
