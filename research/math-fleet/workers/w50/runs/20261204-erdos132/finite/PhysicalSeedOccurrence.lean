import PhysicalGraphSeeds
import PhysicalGraphOccurrence
import MarkedSeedCore

namespace Erdos132.PhysicalSeedOccurrence
open Erdos132.PhysicalMinorCertificate Erdos132.PhysicalGraphOccurrence Erdos132.PhysicalGraphSeeds Erdos132.PhysicalGraphBits

def Pair (u v i j : Nat) := (i=u ∧ j=v) ∨ (i=v ∧ j=u)
def Required (m : Bool) (i j : Nat) := Pair 0 1 i j ∨
  (if m then Pair 2 3 i j ∨ Pair 4 5 i j else Pair 1 2 i j ∨ Pair 3 4 i j)

private instance (m : Bool) (i j : Nat) : Decidable (Required m i j) := by
  unfold Required Pair
  cases m <;> dsimp <;> infer_instance

private theorem required (m : Bool) (i j : Nat) (ii : i<nSites m) (jj : j<nSites m)
    (h : forced m i j=true) : Required m i j := by
  let t := fun (a b : Fin (nSites m)) => forced m a.val b.val=true → Required m a.val b.val
  have finite : ∀a b,t a b := by cases m <;> decide +kernel
  exact finite ⟨i,ii⟩ ⟨j,jj⟩ h

theorem encode (m : Bool) (E : Fin 10→Fin 10→Bool) (sym : ∀a b,E a b=E b a)
    (ir : ∀a,E a a=false) (v : List (Fin 10)) (size : v.length=nSites m) (unique : v.Nodup)
    (edges : ∀i<nSites m,∀j<nSites m,Required m i j→E v[i]! v[j]! = true) :
    ∃k,k<2^(nBits m) ∧ Occurs E (nSites m) (seed m k) := by
  let q (i : Nat) := v[i]!
  let bit (j : Nat) := E (q (optional m)[j]!.1) (q (optional m)[j]!.2)
  let k := pack (nBits m) bit
  have cap : k<2^(nBits m) := pack_lt _ _
  obtain ⟨dim,semantic⟩ := exact_seed m k cap
  refine ⟨k,cap,⟨⟨dim,q,?_,?_⟩⟩⟩
  · intro i hi j hj eq
    have ii : i<v.length := by omega
    have jj : j<v.length := by omega
    change v[i]! = v[j]! at eq
    exact (List.getElem!_inj ii jj unique).mp eq
  · intro i hi j hj
    rw [semantic i hi j hj]
    by_cases same : i=j
    · subst j
      simp [expected,Erdos132.PhysicalSeedParameters.expected,ir]
    cases h : forced m i j with
    | true => simpa [expected,Erdos132.PhysicalSeedParameters.expected,same,h,q] using (edges i hi j hj (required m i j hi hj h)).symm
    | false =>
      obtain ⟨inBits,input⟩ := optional_correct m i j hi hj same h
      simp only [expected,Erdos132.PhysicalSeedParameters.expected,if_neg same,h,Bool.false_eq_true,if_false]
      rw [pack_bit bit inBits]
      change E (q (optional m)[position m i j]!.1) (q (optional m)[position m i j]!.2)=E (q i) (q j)
      rw [input]
      by_cases le : i≤j
      · simp [Nat.min_eq_left le,Nat.max_eq_right le]
      · have ji : j≤i := by omega
        simp [Nat.min_eq_right ji,Nat.max_eq_left ji,sym (q j) (q i)]

theorem initial_path (E : Fin 10→Fin 10→Bool) (sym : ∀a b,E a b=E b a) (ir : ∀a,E a a=false)
    (source : MarkedSeedTemplates.PathSeed (fun a b => E a b=true)) : ∃k<128,Occurs E 5 (seed false k) := by
  obtain ⟨a,b,c,d,e,nd,ab,bc,de⟩ := source
  apply encode false E sym ir [a,b,c,d,e] rfl nd
  intro i hi j hj which
  simp only [Required,Pair,Bool.false_eq_true,if_false] at which
  rcases which with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
  · exact ab
  · exact (sym b a).trans ab
  · exact bc
  · exact (sym c b).trans bc
  · exact de
  · exact (sym e d).trans de

theorem initial_matching (E : Fin 10→Fin 10→Bool) (sym : ∀a b,E a b=E b a) (ir : ∀a,E a a=false)
    (source : MarkedSeedTemplates.MatchingSeed (fun a b => E a b=true)) : ∃k<4096,Occurs E 6 (seed true k) := by
  obtain ⟨a,b,c,d,e,f,nd,ab,cd,ef⟩ := source
  apply encode true E sym ir [a,b,c,d,e,f] rfl nd
  intro i hi j hj which
  simp only [Required,Pair,if_true] at which
  rcases which with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
  · exact ab
  · exact (sym b a).trans ab
  · exact cd
  · exact (sym d c).trans cd
  · exact ef
  · exact (sym f e).trans ef


theorem initial (E : Fin 10→Fin 10→Bool) (sym : ∀a b,E a b=E b a) (ir : ∀a,E a a=false)
    (source : MarkedSeedTemplates.PathSeed (fun a b => E a b=true) ∨
      MarkedSeedTemplates.MatchingSeed (fun a b => E a b=true)) :
    (∃k<128,Occurs E 5 (seed false k)) ∨ (∃k<4096,Occurs E 6 (seed true k)) := by
  rcases source with p|m
  · exact Or.inl (initial_path E sym ir p)
  · exact Or.inr (initial_matching E sym ir m)

end Erdos132.PhysicalSeedOccurrence
#print axioms Erdos132.PhysicalSeedOccurrence.encode
#print axioms Erdos132.PhysicalSeedOccurrence.initial_path
#print axioms Erdos132.PhysicalSeedOccurrence.initial
