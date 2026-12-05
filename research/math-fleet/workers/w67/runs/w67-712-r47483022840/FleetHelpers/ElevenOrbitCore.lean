import FleetHelpers.ElevenBroadData
import FleetHelpers.ElevenDeletion
import FleetHelpers.StageExtension

namespace FleetHelpers.ElevenOrbitCore

open FleetHelpers.ElevenDeletion FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies
open FleetHelpers.VertexDeletion FleetHelpers.VertexLinks FleetHelpers.StageExtension

def IDs : List ElevenBroadCases.CaseID := [.c0,.c1,.c2,.c3,.c4,.c5,.c6,.c7,.c8,.c9,.c10,.c11,.c12,.c13,.c14,.c15,.c16,.c17,.c18,.c19,.c20,.c21,.c22,.c23,.c24,.c25,.c26,.c27,.c28,.c29,.c30,.c31,.c32,.c33]

def tenMasks : List Nat := [1192084322406373489779205803084590755,1192084322406373494543728335819353763,1192094463611175315614417758961004067,1192094463611175315614417776173362851,1228997713655666791015021698410589859,1228997713662599815307684696289963683,1228997713662599815307689094336474659,1228997940824597024175251013303528995,950814800120264502385234662842429027,953410948549531915555485164293058147,1134817047213541579750180997759233635,1134817047832511009097060776503144035,855104802653499003692692999949233827,1228533753233421830776333199022485155,1137714896472488201550907692859780707,379684804002593477574767512307625507,1192563489072005443947296628425862819,947339015746503470837558567911550627,620640402966432866142467703215994579,658007160032504233432924976419942051]

/-- A deletion with a given order and link size belongs to a stage whose base
family is isomorphic to that deletion. -/
def Source (n need : Nat) (H : Family n) : Prop :=
  ∃ id : ElevenBroadCases.CaseID, (ElevenBroadCases.stage id).vertices = n ∧
    (ElevenBroadCases.stage id).need = need ∧
    ∃ π : Equiv.Perm (Fin n), relabel π H = family n (ElevenBroadCases.stage id).base

def AtTen (H : Family 10) : Prop :=
  ∃ mask ∈ tenMasks, ∃ π : Equiv.Perm (Fin 10), relabel π H = family 10 mask

structure Checks : Prop where
  aligned : ∀ id, StageExtension.Aligned (ElevenBroadCases.stage id)
  registered : ∀ id, Registered (ElevenBroadCases.stage id)
  reject : ∀ id x, DualCertificate.Holds (ElevenBroadCases.stage id).model.input x → False

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private theorem following (id : ElevenBroadCases.CaseID) :
    (ElevenBroadCases.stage id).vertices = 8 →
    ∀ row ∈ (ElevenBroadCases.stage id).maps, ∃ j ∈ IDs,
      (ElevenBroadCases.stage j).vertices = 9 ∧ (ElevenBroadCases.stage j).need = 22 ∧
      (ElevenBroadCases.stage j).base = row.target := by
  cases id <;> decide +kernel

private theorem final_masks (id : ElevenBroadCases.CaseID) :
    (ElevenBroadCases.stage id).vertices = 9 →
    ∀ row ∈ (ElevenBroadCases.stage id).maps, row.target ∈ tenMasks := by
  cases id <;> decide +kernel

private theorem extend {n need : Nat} (checks : Checks) (H : Family (n+1)) (v : Fin (n+1))
    (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4)
    (src : Source n need (eraseVertex v H 3)) (cnt : (edgeLink v H).card = need) :
    ∃ id : ElevenBroadCases.CaseID, (ElevenBroadCases.stage id).vertices = n ∧
      ∃ row ∈ (ElevenBroadCases.stage id).maps, ∃ σ : Equiv.Perm (Fin (n+1)),
        relabel σ H = family (n+1) row.target := by
  obtain ⟨id,verts,required,π,base⟩ := src
  subst n
  obtain ⟨r,hr,σ,hσ⟩ := StageExtension.classify_family _ (checks.aligned id)
    (checks.registered id) (checks.reject id) H v π hu hf base (cnt.trans required.symm)
  exact ⟨id,rfl,r,hr,σ,hσ⟩

private theorem grow_from_eight (checks : Checks) :
    Extends (Source 8 17) 17 (Source 9 22) := by
  intro H v hu hf src cnt
  obtain ⟨id,verts,r,hr,σ,hσ⟩ := extend checks H v hu hf src cnt
  obtain ⟨j,_,hv,hn,hb⟩ := following id verts r hr
  refine ⟨j,hv,hn,σ,?_⟩
  rw [hb]
  exact hσ

private theorem grow_from_nine (checks : Checks) (links : ℕ) :
    Extends (Source 9 links) links AtTen := by
  intro H v hu hf src cnt
  obtain ⟨id,verts,r,hr,σ,hσ⟩ := extend checks H v hu hf src cnt
  exact ⟨r.target, final_masks id verts r hr, σ, hσ⟩

/-- The 139 labelled extensions at order eight and 207 extensions at order
nine jointly cover all 75-edge tetrahedron-free families on ten vertices. -/
theorem cover_ten (checks : Checks) (eight : Covers (Source 8 17) 36)
    (nine : Covers (Source 9 21) 54) : Covers AtTen 75 := by
  have nine53 : Covers (Source 9 22) 53 :=
    transfer eight (grow_from_eight checks) SmallOrders.extremal_eight.le (by decide) (by decide)
  exact ElevenDeletion.cover_ten nine53 nine (grow_from_nine checks 22) (grow_from_nine checks 21)

end FleetHelpers.ElevenOrbitCore
