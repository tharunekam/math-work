import AnchoredReconstruction
import AnchoredDeck

namespace Erdos132.FiveColourAnchor

/-- Maps from the original ten-site catalogue numbering to the anchor numbering.
Both maps use low-end-first four-bit digits, one digit per site or hue. -/
structure PackedWitness where
  card : Nat
  word : Nat
  sites : Nat
  hues : Nat
  deriving DecidableEq

def readModel (w : Nat) (i j : Fin 10) : Fin 5 :=
  let a := min i.val j.val
  let b := max i.val j.val
  Fin.ofNat 5 ((w >>> (3*(a*(2*10-a-1)/2+(b-a-1)))) % 8)

def packedSite (s : Nat) (i : Fin 10) : Role (Fin 6) :=
  let j := (s >>> (4*i.val)) % 16
  if j<4 then .corner (Fin.ofNat 4 j) else .outside (Fin.ofNat 6 (j-4))

def packedHue (s : Nat) (i : Fin 5) : Fin 5 := Fin.ofNat 5 ((s >>> (4*i.val)) % 16)

def targetView (alt : Bool) (w : Nat) : Role (Fin 6) → Role (Fin 6) → Fin 5 :=
  view alt (fun i => Erdos132.AnchoredDeck.signature w i.val)
    (fun i j => Fin.ofNat 5 (Erdos132.AnchoredDeck.edge w (min i.val j.val) (max i.val j.val)))

def tested (alt : Bool) (r : PackedWitness) : Bool :=
  decide ((∀ i j : Fin 10, packedSite r.sites i = packedSite r.sites j → i=j) ∧
    (∀ i j : Fin 5, packedHue r.hues i = packedHue r.hues j → i=j) ∧
    ∀ i j : Fin 10, i≠j →
      targetView alt r.card (packedSite r.sites i) (packedSite r.sites j) =
        packedHue r.hues (readModel r.word i j))

/-- The finite test certifies both maps and the hue of every off-diagonal edge. -/
def checked_relabelling (alt : Bool) (r : PackedWitness) (pass : tested alt r = true) :
    Relabelling (readModel r.word) (targetView alt r.card) := by
  obtain ⟨sites,hues,edges⟩ := of_decide_eq_true pass
  exact ⟨packedSite r.sites,packedHue r.hues,fun eq => sites _ _ eq,
    fun eq => hues _ _ eq,edges⟩

theorem maps_of_records {alt : Bool} {records : List PackedWitness} {targets : List Nat}
    (accepted : records.all (fun r => tested alt r && decide (r.word ∈ targets)) = true)
    (z : Nat) (hz : z ∈ records.map PackedWitness.card) :
    ∃ w ∈ targets, Nonempty (Relabelling (readModel w) (targetView alt z)) := by
  obtain ⟨r,hr,hcard⟩ := List.mem_map.mp hz
  have pass := Bool.and_eq_true_iff.mp (List.all_eq_true.mp accepted r hr)
  rw [← hcard]
  exact ⟨r.word,of_decide_eq_true pass.2,⟨checked_relabelling alt r pass.1⟩⟩

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.checked_relabelling
#print axioms Erdos132.FiveColourAnchor.maps_of_records
