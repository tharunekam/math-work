module
prelude
public import MixedFourLinearCertificate

@[expose] public section
namespace Erdos41.MixedFourTwenty
open MixedFourLinearCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

/-- The twenty sites in increasing order. -/
def sites : List Nat := [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]

structure Four where
  b₁ : Nat
  b₂ : Nat
  c₁ : Nat
  c₂ : Nat

def balanced (t : Four) : Bool :=
  t.b₁ < 10 && t.b₂ < 10 && 10 ≤ t.c₁ && t.c₁ < 20 && 10 ≤ t.c₂ && t.c₂ < 20

def physical (t : Four) : Nat :=
  sites[t.b₁]! + sites[t.b₂]! + sites[t.c₁]! + sites[t.c₂]!

def value (f : Nat → Int) (t : Four) : Int := f t.b₁+f t.b₂+f t.c₁+f t.c₂

def Preserves (f : Nat → Int) : Prop :=
  ∀ t u, balanced t=true → balanced u=true → physical t=physical u → value f t=value f u

def collisions : List Row :=
  [[1,0,0,1,-1,0,-1,0,0,0,-1,2,-1,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,2,-2,0,-1,2,-1,0,0,0,0,0,0,0],
   [0,1,-1,0,1,0,-1,0,0,0,1,-1,-1,1,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,1,-2,1,1,-2,1,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,2,-1,0,-1,1,-2,0,1,0,0,0,0,0,0],
   [0,0,1,-1,0,0,0,1,-1,0,1,-1,-1,1,0,0,0,0,0,0],
   [1,-1,1,-1,0,0,0,0,0,0,1,0,-2,0,1,0,0,0,0,0],
   [0,0,1,-2,1,0,0,0,0,0,-1,0,2,0,-1,0,0,0,0,0],
   [1,-1,0,0,-1,1,0,0,0,0,-1,0,2,0,-1,0,0,0,0,0],
   [1,0,-1,0,0,1,0,0,0,-1,1,-1,-1,0,1,0,0,0,0,0],
   [0,1,0,0,-1,1,0,-1,0,0,0,1,-2,1,0,0,0,0,0,0],
   [1,-1,-1,1,0,0,0,0,0,0,-1,1,0,0,1,-1,0,0,0,0],
   [2,0,-2,0,0,0,0,0,0,0,1,0,-1,0,0,-1,1,0,0,0],
   [1,0,1,0,0,0,-1,0,0,-1,1,0,-1,0,-1,0,1,0,0,0],
   [0,2,0,-1,-1,0,0,0,0,0,1,0,0,-1,0,-1,0,1,0,0],
   [1,1,-1,-1,0,0,0,0,0,0,1,0,0,0,0,-2,0,0,1,0],
   [2,-1,0,0,-1,0,0,0,0,0,1,0,0,0,-1,0,0,-1,0,1]]

private theorem k0 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [1,0,0,1,-1,0,-1,0,0,0,-1,2,-1,0,0,0,0,0,0,0]=0 := by
  have s := law ⟨0,3,11,11⟩ ⟨4,6,10,12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 0 + f 3 + f 11 + f 11 = f 4 + f 6 + f 10 + f 12 at s
  simp [evaluate] <;> omega

private theorem k1 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [0,0,0,0,0,0,0,2,-2,0,-1,2,-1,0,0,0,0,0,0,0]=0 := by
  have s := law ⟨7,7,11,11⟩ ⟨8,8,10,12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 7 + f 7 + f 11 + f 11 = f 8 + f 8 + f 10 + f 12 at s
  simp [evaluate] <;> omega

private theorem k2 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [0,1,-1,0,1,0,-1,0,0,0,1,-1,-1,1,0,0,0,0,0,0]=0 := by
  have s := law ⟨1,4,10,13⟩ ⟨2,6,11,12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 1 + f 4 + f 10 + f 13 = f 2 + f 6 + f 11 + f 12 at s
  simp [evaluate] <;> omega

private theorem k3 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [0,0,0,0,0,0,0,1,-2,1,1,-2,1,0,0,0,0,0,0,0]=0 := by
  have s := law ⟨7,9,10,12⟩ ⟨8,8,11,11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 7 + f 9 + f 10 + f 12 = f 8 + f 8 + f 11 + f 11 at s
  simp [evaluate] <;> omega

private theorem k4 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [0,0,0,0,0,0,2,-1,0,-1,1,-2,0,1,0,0,0,0,0,0]=0 := by
  have s := law ⟨6,6,10,13⟩ ⟨7,9,11,11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 6 + f 6 + f 10 + f 13 = f 7 + f 9 + f 11 + f 11 at s
  simp [evaluate] <;> omega

private theorem k5 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [0,0,1,-1,0,0,0,1,-1,0,1,-1,-1,1,0,0,0,0,0,0]=0 := by
  have s := law ⟨2,7,10,13⟩ ⟨3,8,11,12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 2 + f 7 + f 10 + f 13 = f 3 + f 8 + f 11 + f 12 at s
  simp [evaluate] <;> omega

private theorem k6 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [1,-1,1,-1,0,0,0,0,0,0,1,0,-2,0,1,0,0,0,0,0]=0 := by
  have s := law ⟨0,2,10,14⟩ ⟨1,3,12,12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 0 + f 2 + f 10 + f 14 = f 1 + f 3 + f 12 + f 12 at s
  simp [evaluate] <;> omega

private theorem k7 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [0,0,1,-2,1,0,0,0,0,0,-1,0,2,0,-1,0,0,0,0,0]=0 := by
  have s := law ⟨2,4,12,12⟩ ⟨3,3,10,14⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 2 + f 4 + f 12 + f 12 = f 3 + f 3 + f 10 + f 14 at s
  simp [evaluate] <;> omega

private theorem k8 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [1,-1,0,0,-1,1,0,0,0,0,-1,0,2,0,-1,0,0,0,0,0]=0 := by
  have s := law ⟨0,5,12,12⟩ ⟨1,4,10,14⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 0 + f 5 + f 12 + f 12 = f 1 + f 4 + f 10 + f 14 at s
  simp [evaluate] <;> omega

private theorem k9 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [1,0,-1,0,0,1,0,0,0,-1,1,-1,-1,0,1,0,0,0,0,0]=0 := by
  have s := law ⟨0,5,10,14⟩ ⟨2,9,11,12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 0 + f 5 + f 10 + f 14 = f 2 + f 9 + f 11 + f 12 at s
  simp [evaluate] <;> omega

private theorem k10 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [0,1,0,0,-1,1,0,-1,0,0,0,1,-2,1,0,0,0,0,0,0]=0 := by
  have s := law ⟨1,5,11,13⟩ ⟨4,7,12,12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 1 + f 5 + f 11 + f 13 = f 4 + f 7 + f 12 + f 12 at s
  simp [evaluate] <;> omega

private theorem k11 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [1,-1,-1,1,0,0,0,0,0,0,-1,1,0,0,1,-1,0,0,0,0]=0 := by
  have s := law ⟨0,3,11,14⟩ ⟨1,2,10,15⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 0 + f 3 + f 11 + f 14 = f 1 + f 2 + f 10 + f 15 at s
  simp [evaluate] <;> omega

private theorem k12 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [2,0,-2,0,0,0,0,0,0,0,1,0,-1,0,0,-1,1,0,0,0]=0 := by
  have s := law ⟨0,0,10,16⟩ ⟨2,2,12,15⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 0 + f 0 + f 10 + f 16 = f 2 + f 2 + f 12 + f 15 at s
  simp [evaluate] <;> omega

private theorem k13 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [1,0,1,0,0,0,-1,0,0,-1,1,0,-1,0,-1,0,1,0,0,0]=0 := by
  have s := law ⟨0,2,10,16⟩ ⟨6,9,12,14⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 0 + f 2 + f 10 + f 16 = f 6 + f 9 + f 12 + f 14 at s
  simp [evaluate] <;> omega

private theorem k14 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [0,2,0,-1,-1,0,0,0,0,0,1,0,0,-1,0,-1,0,1,0,0]=0 := by
  have s := law ⟨1,1,10,17⟩ ⟨3,4,13,15⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 1 + f 1 + f 10 + f 17 = f 3 + f 4 + f 13 + f 15 at s
  simp [evaluate] <;> omega

private theorem k15 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [1,1,-1,-1,0,0,0,0,0,0,1,0,0,0,0,-2,0,0,1,0]=0 := by
  have s := law ⟨0,1,10,18⟩ ⟨2,3,15,15⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 0 + f 1 + f 10 + f 18 = f 2 + f 3 + f 15 + f 15 at s
  simp [evaluate] <;> omega

private theorem k16 (f : Nat → Int) (law : Preserves f) :
    evaluate f 0 [2,-1,0,0,-1,0,0,0,0,0,1,0,0,0,-1,0,0,-1,0,1]=0 := by
  have s := law ⟨0,0,10,19⟩ ⟨1,4,14,17⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change f 0 + f 0 + f 10 + f 19 = f 1 + f 4 + f 14 + f 17 at s
  simp [evaluate] <;> omega

private theorem cons_valid {P : Row → Prop} {x : Row} {xs : List Row}
    (first : P x) (others : ∀t∈xs,P t) : ∀t∈x::xs,P t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|tail
  · exact first
  · exact others t tail

theorem kills (f : Nat → Int) (law : Preserves f) :
    ∀x∈collisions,evaluate f 0 x=0 := by
  exact
    cons_valid (k0 f law) (
      cons_valid (k1 f law) (
        cons_valid (k2 f law) (
          cons_valid (k3 f law) (
            cons_valid (k4 f law) (
              cons_valid (k5 f law) (
                cons_valid (k6 f law) (
                  cons_valid (k7 f law) (
                    cons_valid (k8 f law) (
                      cons_valid (k9 f law) (
                        cons_valid (k10 f law) (
                          cons_valid (k11 f law) (
                            cons_valid (k12 f law) (
                              cons_valid (k13 f law) (
                                cons_valid (k14 f law) (
                                  cons_valid (k15 f law) (
                                    cons_valid (k16 f law) (
                                      fun x hx => (List.not_mem_nil hx).elim)))))))))))))))))

end Erdos41.MixedFourTwenty
#print axioms Erdos41.MixedFourTwenty.kills
