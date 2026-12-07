import FleetHelpers.PairStarRestoration
import FleetHelpers.VertexDeletion

namespace FleetHelpers.MarkedDeletionSum
open Finset
open FleetHelpers.PairStarRestoration
open FleetHelpers.VertexDeletion
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def third (F : Finset (Finset V)) (a b : V) := univ.filter (fun v => v≠a ∧ v≠b ∧ triple a b v∈F)
def without (F : Finset (Finset V)) (v : V) := F.filter (fun T => v∉T)

theorem thirdImage (F : Finset (Finset V)) (u : F.IsUniform 3) (a b : V) (ab : a≠b) :
    star a b (third F a b)=coedges F a b := by
  classical
  ext T
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2.2.2,by simp [triple],by simp [triple]⟩
  · intro ht
    obtain ⟨hf,ha,hb⟩ := mem_filter.mp ht
    have hba : b∈T.erase a := mem_erase.mpr ⟨Ne.symm ab,hb⟩
    have one : ((T.erase a).erase b).card=1 := by rw [card_erase_of_mem hba,card_erase_of_mem ha,u T hf]
    obtain ⟨x,eq⟩ := card_eq_one.mp one
    have hx : x∈(T.erase a).erase b := eq.symm ▸ mem_singleton_self x
    have XA := (mem_erase.mp (mem_erase.mp hx).2).1
    have XB := (mem_erase.mp hx).1
    have name : triple a b x=T := by
      change insert a (insert b {x})=T
      rw [←eq,insert_erase hba,insert_erase ha]
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,XA,XB,name.symm ▸ hf⟩,name⟩

omit [Fintype V] in
private theorem starSize (a b : V) (S : Finset V) (away : ∀ x∈S,x≠a ∧ x≠b) : (star a b S).card=S.card := by
  apply card_image_of_injOn
  intro x hx y _ eq
  have member : x∈triple a b y := eq ▸ (by simp [triple] : x∈triple a b x)
  simpa [triple,(away x hx).1,(away x hx).2] using member

theorem thirdCard (F : Finset (Finset V)) (u : F.IsUniform 3) (a b : V) (ab : a≠b) :
    (third F a b).card=(coedges F a b).card := by
  rw [←thirdImage F u a b ab]
  exact (starSize a b _ (fun _ h => ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩)).symm

theorem deleteThird (F : Finset (Finset V)) (u : F.IsUniform 3) (a b v : V)
    (ab : a≠b) (va : v≠a) (vb : v≠b) :
    (coedges (without F v) a b).card=((third F a b).erase v).card := by
  have uniform : (without F v).IsUniform 3 := fun _ ht => u _ (mem_filter.mp ht).1
  rw [←thirdCard (without F v) uniform a b ab]
  congr 1
  ext x
  simp only [third,without,mem_filter,mem_univ,true_and,mem_erase,triple,mem_insert,mem_singleton]
  grind

theorem mapCodegree {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (F : Finset (Finset α)) (a b : α) :
    (coedges F a b).card=(coedges (F.image (fun T => T.map f)) (f a) (f b)).card := by
  have eq : (coedges F a b).image (fun T => T.map f)=coedges (F.image (fun T => T.map f)) (f a) (f b) := by
    ext T
    constructor
    · intro ht
      obtain ⟨U,hU,rfl⟩ := mem_image.mp ht
      have data := mem_filter.mp hU
      exact mem_filter.mpr ⟨mem_image.mpr ⟨U,data.1,rfl⟩,mem_map.mpr ⟨a,data.2.1,rfl⟩,mem_map.mpr ⟨b,data.2.2,rfl⟩⟩
    · intro ht
      obtain ⟨near,ha,hb⟩ := mem_filter.mp ht
      obtain ⟨U,hU,rfl⟩ := mem_image.mp near
      obtain ⟨i,hi,eq1⟩ := mem_map.mp ha
      obtain ⟨j,hj,eq2⟩ := mem_map.mp hb
      exact mem_image.mpr ⟨U,mem_filter.mpr ⟨hU,f.injective eq1 ▸ hi,f.injective eq2 ▸ hj⟩,rfl⟩
  have c := congrArg Finset.card eq
  rwa [card_image_of_injective _ (map_injective f)] at c

theorem markedSum {n : Nat} (F : Finset (Finset (Fin (n+1)))) (a b : Fin (n+1)) (ab : a≠b)
    (u : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4) (c U : Nat) (M : Nat → Nat)
    (count : (coedges F a b).card=c)
    (ordinary : ∀ K : Finset (Finset (Fin n)),K.IsUniform 3 → ¬K.ContainsCompleteHypergraph 3 4 → K.card≤U)
    (marked : ∀ (K : Finset (Finset (Fin n))) (i j : Fin n),i≠j → K.IsUniform 3 →
      ¬K.ContainsCompleteHypergraph 3 4 → K.card≤M (coedges K i j).card) :
    F.card*(n+1-3)≤2*U+c*M (c-1)+(n-1-c)*M c := by
  classical
  let S := third F a b
  let P : Finset (Fin (n+1)) := {a,b}
  let Q := (univ \ P) \ S
  have ps : P.card=2 := by simp [P,ab]
  have ss : S.card=c := (thirdCard F u a b ab).trans count
  have sep : Disjoint P S := by
    apply Finset.disjoint_left.mpr
    intro x hp hx
    have h := (mem_filter.mp hx).2
    rcases mem_insert.mp hp with eq|single
    · exact h.1 eq
    · exact h.2.1 (mem_singleton.mp single)
  have incl : S⊆univ \ P := fun x hx => mem_sdiff.mpr ⟨mem_univ _,fun hp => disjoint_left.mp sep hp hx⟩
  have qs : Q.card=n-1-c := by
    rw [show Q=(univ\P)\S from rfl,card_sdiff_of_subset incl,card_sdiff_of_subset (subset_univ P),ps,ss,card_univ,Fintype.card_fin]
    omega
  have disj : Disjoint (P∪S) Q := by
    apply Finset.disjoint_left.mpr
    intro x old rest
    rcases mem_union.mp old with h|h
    · exact (mem_sdiff.mp (mem_sdiff.mp rest).1).2 h
    · exact (mem_sdiff.mp rest).2 h
  have union : (P∪S)∪Q=univ := by
    ext x
    simp only [Q,mem_union,mem_sdiff,mem_univ,true_and,iff_true]
    tauto
  let N := fun v => (eraseVertex v F 3).card
  have boundP (v : Fin (n+1)) (_ : v∈P) : N v≤U :=
    ordinary _ (eraseVertex_uniform v F) (eraseVertex_free v F safe)
  have boundOff (v : Fin (n+1)) (off : v∉P) : N v≤M (S.erase v).card := by
    have va : a≠v := fun eq => off (eq ▸ (by simp [P] : a∈P))
    have vb : b≠v := fun eq => off (eq ▸ (by simp [P] : b∈P))
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq va
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq vb
    have different : i≠j := fun ij => ab (hi.symm.trans ((congrArg v.succAbove ij).trans hj))
    have cm := mapCodegree v.succAboveEmb (eraseVertex v F 3) i j
    rw [eraseVertex_image v F u] at cm
    change (coedges (eraseVertex v F 3) i j).card=(coedges (without F v) (v.succAbove i) (v.succAbove j)).card at cm
    rw [hi,hj,deleteThird F u a b v ab (Ne.symm va) (Ne.symm vb)] at cm
    have child := marked _ i j different (eraseVertex_uniform v F) (eraseVertex_free v F safe)
    rw [cm] at child
    exact child
  have sP : ∑ v ∈ P,N v≤∑ _ ∈ P,U := sum_le_sum boundP
  have sS : ∑ v ∈ S,N v≤∑ _ ∈ S,M (c-1) := by
    apply sum_le_sum
    intro v hv
    have d := boundOff v (fun h => disjoint_left.mp sep h hv)
    simpa [card_erase_of_mem hv,ss] using d
  have sQ : ∑ v ∈ Q,N v≤∑ _ ∈ Q,M c := by
    apply sum_le_sum
    intro v hv
    have z := mem_sdiff.mp hv
    have d := boundOff v (mem_sdiff.mp z.1).2
    simpa [erase_eq_of_notMem z.2,ss] using d
  simp only [sum_const,nsmul_eq_mul,ps,ss,qs] at sP sS sQ
  have eq := sum_deletions F u
  change (∑ v,N v)=F.card*(n+1-3) at eq
  rw [←union,Finset.sum_union disj,Finset.sum_union sep] at eq
  rw [←eq]
  exact Nat.add_le_add (Nat.add_le_add sP sS) sQ

#print axioms thirdImage
#print axioms thirdCard
#print axioms mapCodegree
#print axioms markedSum
end FleetHelpers.MarkedDeletionSum
