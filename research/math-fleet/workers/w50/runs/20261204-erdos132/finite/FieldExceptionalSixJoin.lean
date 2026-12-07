import FieldExceptionalPairTriple

namespace Erdos132.FieldTables.Exceptional
open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded Listed core_card)
open Erdos132.PatternRestriction (Colouring Realizable Embedding)
open Erdos132.Coverage (packed)
open Erdos132.Coverage.Catalogue (Id codes)
open Signature Signature.Data Leaves

def allowed (mask : Nat) (l : Fin 5) : Bool := (mask >>> l.val)%2==1

/-- A global maximum core is excluded once the actual singleton rows,
every rejected pair label and all compatible triples have been certified. -/
theorem six_join {w : Nat} (pool : List Nat) (accepted : Nat → List Nat)
    (mask : Fin pool.length → Fin pool.length → Nat)
    (classes : ∀ d : Colouring 6 4,Realizable d →
      ∃ j : Id,Listed 6 j ∧ Nonempty (Embedding (packed 6 (codes j)) d))
    (valid : ∀ i j : Fin 6,i≠j → old w i j<4)
    (recognize : ∀ m : Fin 6,∀ t<1024,score (replaced w m t)∈scores6 → t∈accepted m.val)
    (single : ∀ m : Fin 6,∀ t∈accepted m.val,SingleAlternatives 6 w m t pool)
    (pairRule : ∀ i j : Fin pool.length,i<j → ∀ l : Fin 5,
      allowed (mask i j) l=true ∨ Blocked 6 (pair w (pool.get i) (pool.get j) l))
    (terminal : ∀ i j k : Fin pool.length,i<j → j<k → ∀ u v z : Fin 5,
      allowed (mask i j) u=true → allowed (mask i k) v=true → allowed (mask j k) z=true →
      impossibleNine (triple w (pool.get i) (pool.get j) (pool.get k) u v z)=true) :
    GlobalRootExcluded 6 w := by
  classical
  intro A x R ctx largest measured
  have cap (C : Finset Plane) (sub : C⊆A) (safe : avoids C (R 4)) : C.card≤6 :=
    (core_card ctx) ▸ largest.2.2 C sub safe
  have base (i j : Fin 6) (ne : i≠j) := old_distance ctx valid measured ne
  obtain ⟨i,j,k,p,q,r,ij,jk,pin,qin,rin,pout,qout,rout,pq,pr,qr,pa,qb,rc⟩ :=
    select_three ctx cap classes valid base accepted pool recognize single
  obtain ⟨du,hu,epq⟩ := ctx.measured p pin q qin pq
  obtain ⟨dv,hv,epr⟩ := ctx.measured p pin r rin pr
  obtain ⟨dz,hz,eqr⟩ := ctx.measured q qin r rin qr
  let u : Fin 5 := ⟨du,by omega⟩
  let v : Fin 5 := ⟨dv,by omega⟩
  let z : Fin 5 := ⟨dz,by omega⟩
  have use {a b : Fin pool.length} (ab : a<b) {P Q : Plane} (pA : P∈A) (qA : Q∈A)
      (pO : P∉physicalCore 6 x) (qO : Q∉physicalCore 6 x) (ne : P≠Q)
      (ps : Star (n:=6) x R P (pool.get a)) (qs : Star (n:=6) x R Q (pool.get b))
      (l : Fin 5) (eq : dist P Q=R l.val) : allowed (mask a b) l=true := by
    rcases pairRule a b ab l with h|bad
    · exact h
    · obtain ⟨f,mem,actual⟩ := physical_pair ctx pA qA pO qO ne ps qs base l eq
      exact (bad ctx cap f mem actual).elim
  have invalid := terminal i j k ij jk u v z
    (use ij pin qin pout qout pq pa qb u epq)
    (use (ij.trans jk) pin rin pout rout pr pa rc v epr)
    (use jk qin rin qout rout qr qb rc z eqr)
  obtain ⟨f,mem,actual,core⟩ := physical_triple ctx pin qin rin pout qout rout pq pr qr pa qb rc
    base u v z epq epr eqr
  exact nine_budget ctx rfl f mem actual core invalid

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.six_join
