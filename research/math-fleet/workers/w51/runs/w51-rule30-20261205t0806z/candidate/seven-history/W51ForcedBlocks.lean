import W51ForcedPacked

/-! Assemble eight disjoint 32-row kernel checks into a 256-case table. -/
namespace W51.ForcedBlocks
open W51.ForcedPacked

def initial (data i : Nat) := (data >>> (64*i))%2^64
def hit (data i : Nat) := (data >>> (7*i))%128
def Row (phase rows hits i : Nat) := Witnessed phase i (initial rows i) (hit hits i)
instance (phase rows hits i : Nat) : Decidable (Row phase rows hits i) := by
  unfold Row
  infer_instance

private theorem cover (P : Nat → Prop)
    (block0 : ∀ j : Fin 32, P (j.val))
    (block1 : ∀ j : Fin 32, P (32+j.val))
    (block2 : ∀ j : Fin 32, P (64+j.val))
    (block3 : ∀ j : Fin 32, P (96+j.val))
    (block4 : ∀ j : Fin 32, P (128+j.val))
    (block5 : ∀ j : Fin 32, P (160+j.val))
    (block6 : ∀ j : Fin 32, P (192+j.val))
    (block7 : ∀ j : Fin 32, P (224+j.val))
    (c : Fin 256) : P c.val := by
  have small := c.isLt
  by_cases h0 : c.val<32
  · exact block0 ⟨c.val,h0⟩
  by_cases h1 : c.val<64
  · let i : Fin 32 := ⟨c.val-32,by omega⟩
    have index : 32+i.val=c.val := by dsimp only [i]; omega
    simpa only [index] using block1 i
  by_cases h2 : c.val<96
  · let i : Fin 32 := ⟨c.val-64,by omega⟩
    have index : 64+i.val=c.val := by dsimp only [i]; omega
    simpa only [index] using block2 i
  by_cases h3 : c.val<128
  · let i : Fin 32 := ⟨c.val-96,by omega⟩
    have index : 96+i.val=c.val := by dsimp only [i]; omega
    simpa only [index] using block3 i
  by_cases h4 : c.val<160
  · let i : Fin 32 := ⟨c.val-128,by omega⟩
    have index : 128+i.val=c.val := by dsimp only [i]; omega
    simpa only [index] using block4 i
  by_cases h5 : c.val<192
  · let i : Fin 32 := ⟨c.val-160,by omega⟩
    have index : 160+i.val=c.val := by dsimp only [i]; omega
    simpa only [index] using block5 i
  by_cases h6 : c.val<224
  · let i : Fin 32 := ⟨c.val-192,by omega⟩
    have index : 192+i.val=c.val := by dsimp only [i]; omega
    simpa only [index] using block6 i
  let i : Fin 32 := ⟨c.val-224,by omega⟩
  have index : 224+i.val=c.val := by dsimp only [i]; omega
  simpa only [index] using block7 i

theorem table (phase rows hits : Nat)
    (b0 : ∀ j : Fin 32, Row phase rows hits (j.val))
    (b1 : ∀ j : Fin 32, Row phase rows hits (32+j.val))
    (b2 : ∀ j : Fin 32, Row phase rows hits (64+j.val))
    (b3 : ∀ j : Fin 32, Row phase rows hits (96+j.val))
    (b4 : ∀ j : Fin 32, Row phase rows hits (128+j.val))
    (b5 : ∀ j : Fin 32, Row phase rows hits (160+j.val))
    (b6 : ∀ j : Fin 32, Row phase rows hits (192+j.val))
    (b7 : ∀ j : Fin 32, Row phase rows hits (224+j.val))
    (c : Fin 256) : ∃ x, x<2^64 ∧ Accepts phase c.val x := by
  have checked := cover (Row phase rows hits) b0 b1 b2 b3 b4 b5 b6 b7 c
  exact ⟨initial rows c.val,Nat.mod_lt _ (by decide),accepts_of_witness _ _ _ _ checked⟩

#print axioms table
end W51.ForcedBlocks
