import DiameterMatchingCrossings
import FieldCoreContext
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Amit and Claude, *The Largest Planar Seven-Distance Sets*, Lemma 8(3),
gives the independence bound using the cycle structure of a diameter graph.
Here the degree argument uses separation by one diameter line and the
Hopf–Pannwitz bound on the total number of diameter pairs.
-/

namespace Erdos132.DiameterIndependentHalf
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables (avoids)
open Erdos132.DiameterMatchingCrossings (side separate)
open scoped Classical

abbrev Upper (A : Finset Plane) (d : ℝ) := ∀ x∈A,∀ y∈A,dist x y≤d

noncomputable def nbr (A : Finset Plane) (d : ℝ) (a : Plane) :=
  A.filter (fun b => dist a b=d)

/-- Removing the ends of a diameter leaves a bipartite diameter graph. Its
two independent classes are cut out by one oriented line, including sites
on that line in the nonpositive part. -/
theorem split_ends {A : Finset Plane} {d : ℝ} {a b : Plane}
    (ha : a∈A) (hb : b∈A) (ne : a≠b) (ab : dist a b=d) (upper : Upper A d) :
    ∃ L R : Finset Plane,L⊆A ∧ R⊆A ∧ Disjoint L R ∧ a∉L ∧ a∉R ∧ b∉L ∧ b∉R ∧
      avoids L d ∧ avoids R d ∧ L.card+R.card+2=A.card := by
  classical
  let S := (A.erase a).erase b
  let L := S.filter (fun x => 0<side a b x)
  let R := S.filter (fun x => ¬0<side a b x)
  have ends {p : Plane} (hp : p∈S) : p∈A ∧ p≠a ∧ p≠b := by
    obtain ⟨pb,rest⟩ := Finset.mem_erase.mp hp
    obtain ⟨pa,pA⟩ := Finset.mem_erase.mp rest
    exact ⟨pA,pa,pb⟩
  have li {p : Plane} (hp : p∈L) := ends (Finset.mem_filter.mp hp).1
  have ri {p : Plane} (hp : p∈R) := ends (Finset.mem_filter.mp hp).1
  have cut {x y : Plane} (hx : x∈S) (hy : y∈S) (xy : dist x y=d) :
      side a b x * side a b y<0 := by
    have px := ends hx
    have py := ends hy
    exact separate ha hb px.1 py.1 ab xy px.2.1 px.2.2 py.2.1 py.2.2 upper
  have dis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  refine ⟨L,R,fun _ h => (li h).1,fun _ h => (ri h).1,dis,fun h => (li h).2.1 rfl,
    fun h => (ri h).2.1 rfl,fun h => (li h).2.2 rfl,fun h => (ri h).2.2 rfl,?_,?_,?_⟩
  · intro x hx y hy _ eq
    have X := Finset.mem_filter.mp hx
    have Y := Finset.mem_filter.mp hy
    exact (not_lt_of_ge (mul_nonneg X.2.le Y.2.le)) (cut X.1 Y.1 eq)
  · intro x hx y hy _ eq
    have X := Finset.mem_filter.mp hx
    have Y := Finset.mem_filter.mp hy
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt X.2)
      (le_of_not_gt Y.2))) (cut X.1 Y.1 eq)
  · have count : L.card+R.card=S.card :=
      Finset.card_filter_add_card_filter_not (s:=S) (fun x => 0<side a b x)
    have bIn : b∈A.erase a := Finset.mem_erase.mpr ⟨ne.symm,hb⟩
    have first := Finset.card_erase_add_one ha
    have second := Finset.card_erase_add_one bIn
    change ((A.erase a).erase b).card+1=(A.erase a).card at second
    change L.card+R.card=((A.erase a).erase b).card at count
    omega

/-- The degree sum bound for the physical diameter graph, including its
isolated sites, follows by partitioning its actual directed arcs by first site. -/
theorem degree_sum {A : Finset Plane} {d : ℝ} (pos : 0<d) (upper : Upper A d) :
    (∑ a∈A,(nbr A d a).card)≤2*A.card := by
  classical
  let F := A.offDiag.filter (fun e => dist e.1 e.2=d)
  have row (a : Plane) (aA : a∈A) :
      (F.filter (fun e => e.1=a)).card=(nbr A d a).card := by
    apply Finset.card_bij' (fun e _ => e.2) (fun b _ => (a,b))
    · intro e he
      obtain ⟨inside,eq⟩ := Finset.mem_filter.mp he
      obtain ⟨off,h⟩ := Finset.mem_filter.mp inside
      exact Finset.mem_filter.mpr ⟨(Finset.mem_offDiag.mp off).2.1,eq ▸ h⟩
    · intro b hb
      obtain ⟨bA,h⟩ := Finset.mem_filter.mp hb
      have ab : a≠b := by rintro rfl; exact pos.ne (by simpa using h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨aA,bA,ab⟩,h⟩,rfl⟩
    · intro e he
      apply Prod.ext
      · exact (Finset.mem_filter.mp he).2.symm
      · rfl
    · intro b hb
      rfl
  have all : F.filter (fun e => e.1∈A)=F := by
    apply Finset.filter_eq_self.mpr
    intro e he
    exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1).1
  have sum := Finset.sum_card_fiberwise_eq_card_filter F A Prod.fst
  rw [all] at sum
  have total : (∑ a∈A,(nbr A d a).card)=F.card := by
    rw [←sum]
    exact Finset.sum_congr rfl (fun a ha => (row a ha).symm)
  rw [total]
  simpa only [Nat.mul_comm] using Erdos132.DiameterArc.diameter_edges A d pos upper

private theorem insert_free {S : Finset Plane} {a : Plane} {d : ℝ}
    (free : avoids S d) (miss : ∀ b∈S,dist a b≠d) : avoids (insert a S) d := by
  intro u hu v hv ne
  rcases Finset.mem_insert.mp hu with rfl|uH
  · rcases Finset.mem_insert.mp hv with rfl|vH
    · exact (ne rfl).elim
    · exact miss _ vH
  · rcases Finset.mem_insert.mp hv with rfl|vH
    · simpa only [dist_comm u a] using miss u uH
    · exact free u uH v vH ne

private theorem low_degree {A : Finset Plane} {d : ℝ} (size : 0<A.card)
    (cap : (∑ u∈A,(nbr A d u).card)≤2*A.card) : ∃ a∈A,(nbr A d a).card≤2 := by
  by_contra! missing
  have h : (∑ _∈A,3)≤∑ u∈A,(nbr A d u).card := by
    apply Finset.sum_le_sum
    intro a ha
    have := missing a ha
    omega
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  omega

/-- At least half of any even number of planar sites can be retained
while avoiding every pair at a given upper-bound distance. -/
theorem even_half {A : Finset Plane} {d : ℝ} {m : Nat} (pos : 0<d)
    (upper : Upper A d) (size : A.card=2*m) :
    ∃ B⊆A,m≤B.card ∧ avoids B d := by
  classical
  by_cases empty : m=0
  · subst m
    exact ⟨∅,Finset.empty_subset _,by simp,by simp [avoids]⟩
  obtain ⟨a,ha,small⟩ := low_degree (show 0<A.card by omega) (degree_sum pos upper)
  by_cases isolated : (nbr A d a).card=0
  · let T := A.erase a
    have sizeT := Finset.card_erase_add_one ha
    have miss (b : Plane) (hb : b∈A) : dist a b≠d := by
      intro e
      have nb : b∈nbr A d a := Finset.mem_filter.mpr ⟨hb,e⟩
      have := Finset.card_pos.mpr ⟨b,nb⟩
      omega
    by_cases has : ∃ b∈T,∃ c∈T,dist b c=d
    · obtain ⟨b,hb,c,hc,edge⟩ := has
      have bc : b≠c := by rintro rfl; exact pos.ne (by simpa using edge)
      obtain ⟨L,R,lT,rT,_,_,_,_,_,lf,rf,sum⟩ := split_ends hb hc bc edge
        (fun u hu v hv => upper u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
      have add (S : Finset Plane) (sub : S⊆T) (free : avoids S d) (enough : m≤S.card+1) :
          ∃ B⊆A,m≤B.card ∧ avoids B d := by
        have sa : S⊆A := fun u h => Finset.mem_of_mem_erase (sub h)
        have no : a∉S := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
        exact ⟨insert a S,Finset.insert_subset_iff.mpr ⟨ha,sa⟩,
          (Finset.card_insert_of_notMem no).symm ▸ enough,insert_free free (fun u hu => miss u (sa hu))⟩
      change L.card+R.card+2=(A.erase a).card at sum
      by_cases enough : m≤L.card+1
      · exact add L lT lf enough
      · exact add R rT rf (by omega)
    · refine ⟨T,Finset.erase_subset _ _,by change m≤(A.erase a).card; omega,?_⟩
      intro b hb c hc _ same
      exact has ⟨b,hb,c,hc,same⟩
  · obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(nbr A d a).card by omega)
    have bA := (Finset.mem_filter.mp hb).1
    have ab := (Finset.mem_filter.mp hb).2
    have ne : a≠b := by rintro rfl; exact pos.ne (by simpa using ab)
    obtain ⟨L,R,lA,rA,dis,aL,aR,bL,bR,lf,rf,sum⟩ := split_ends ha bA ne ab upper
    by_cases leftLarge : m≤L.card
    · exact ⟨L,lA,leftLarge,lf⟩
    by_cases rightLarge : m≤R.card
    · exact ⟨R,rA,rightLarge,rf⟩
    have add (S : Finset Plane) (sub : S⊆A) (no : a∉S) (free : avoids S d)
        (enough : m≤S.card+1) (none : ∀ p∈S,dist a p≠d) :
        ∃ B⊆A,m≤B.card ∧ avoids B d :=
      ⟨insert a S,Finset.insert_subset_iff.mpr ⟨ha,sub⟩,
        (Finset.card_insert_of_notMem no).symm ▸ enough,insert_free free none⟩
    by_cases hit : ∃ x∈L,dist a x=d
    · obtain ⟨x,xL,ax⟩ := hit
      apply add R rA aR rf (by omega)
      intro y yR ay
      have bx : b≠x := fun e => bL (e.symm ▸ xL)
      have by' : b≠y := fun e => bR (e.symm ▸ yR)
      have xy : x≠y := fun e => Finset.disjoint_left.mp dis xL (e.symm ▸ yR)
      have incl : ({b,x,y} : Finset Plane)⊆nbr A d a := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact hb
        · exact Finset.mem_filter.mpr ⟨lA xL,ax⟩
        · exact Finset.mem_filter.mpr ⟨rA yR,ay⟩
      have le := Finset.card_le_card incl
      simp [bx,by',xy] at le
      omega
    · exact add L lA aL lf (by omega) (fun x hx eq => hit ⟨x,hx,eq⟩)

/-- The only odd sets where every diameter-free subset has at most floor(n/2)
sites are those whose diameter graph has precisely two neighbours at each site. -/
theorem odd_tight {A : Finset Plane} {d : ℝ} {m : Nat} (pos : 0<d)
    (upper : Upper A d) (size : A.card=2*m+1)
    (tight : ∀ B⊆A,avoids B d → B.card≤m) : ∀ a∈A,(nbr A d a).card=2 := by
  classical
  have lower (a : Plane) (ha : a∈A) : 2≤(nbr A d a).card := by
    by_contra! low
    by_cases isolated : (nbr A d a).card=0
    · let T := A.erase a
      have sz := Finset.card_erase_add_one ha
      have sizeT : T.card=2*m := by change (A.erase a).card=2*m; omega
      obtain ⟨B,sub,big,free⟩ := even_half (A:=T) pos
        (fun u hu v hv => upper u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)) sizeT
      have ba : B⊆A := fun u hu => Finset.mem_of_mem_erase (sub hu)
      have no : a∉B := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
      have avoid := insert_free free (a:=a) (by
        intro u hu eq
        have inN : u∈nbr A d a := Finset.mem_filter.mpr ⟨ba hu,eq⟩
        have := Finset.card_pos.mpr ⟨u,inN⟩
        omega)
      have small := tight (insert a B) (Finset.insert_subset_iff.mpr ⟨ha,ba⟩) avoid
      rw [Finset.card_insert_of_notMem no] at small
      omega
    · obtain ⟨b,only⟩ := Finset.card_eq_one.mp (show (nbr A d a).card=1 by omega)
      have mem : b∈nbr A d a := by rw [only]; simp
      obtain ⟨hb,ab⟩ := Finset.mem_filter.mp mem
      have ne : a≠b := by rintro rfl; exact pos.ne (by simpa using ab)
      obtain ⟨L,R,lA,rA,_,aL,aR,bL,bR,lf,rf,sum⟩ := split_ends ha hb ne ab upper
      have cap (S : Finset Plane) (sub : S⊆A) (aS : a∉S) (bS : b∉S) (free : avoids S d) :
          S.card+1≤m := by
        have none (u : Plane) (hu : u∈S) : dist a u≠d := by
          intro dd
          have h : u∈nbr A d a := Finset.mem_filter.mpr ⟨sub hu,dd⟩
          rw [only,Finset.mem_singleton] at h
          exact bS (h ▸ hu)
        have le := tight (insert a S) (Finset.insert_subset_iff.mpr ⟨ha,sub⟩) (insert_free free none)
        simpa only [Finset.card_insert_of_notMem aS] using le
      have hL := cap L lA aL bL lf
      have hR := cap R rA aR bR rf
      omega
  intro a ha
  let f := fun v : Plane => (nbr A d v).card
  have total := degree_sum pos upper
  have lowRest : (∑ _∈A.erase a,2)≤∑ u∈A.erase a,f u := by
    apply Finset.sum_le_sum
    intro u h
    exact lower u (Finset.mem_of_mem_erase h)
  simp only [Finset.sum_const,nsmul_eq_mul] at lowRest
  have sum := Finset.sum_erase_add A f ha
  have num := Finset.card_erase_add_one ha
  have lo := lower a ha
  change (∑ u∈A,f u)≤2*A.card at total
  change 2≤f a at lo
  change f a=2
  omega

end Erdos132.DiameterIndependentHalf
#print axioms Erdos132.DiameterIndependentHalf.split_ends
#print axioms Erdos132.DiameterIndependentHalf.degree_sum
#print axioms Erdos132.DiameterIndependentHalf.even_half
#print axioms Erdos132.DiameterIndependentHalf.odd_tight
