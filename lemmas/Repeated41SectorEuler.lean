module
prelude
public import Repeated41AurifeuilleanCount
import Init.Data.List.Perm
import Init.Data.List.Pairwise
import Init.Data.Nat.Dvd
import Init.RCases
import Init.Omega

@[expose] public section
namespace Repeated41SectorEuler
open Repeated41ForestSplit Repeated41SectorCount Repeated41FactorizationCover
open Repeated41SectorValues Repeated41SectorSeeds

/-- Retain the multiplicities when splitting the factors of a nonzero multiple. -/
private theorem factors_nodup (F : Factorization) {x B : Nat} (hB : B≠0)
    (nd : (F.factors B).Nodup) (dv : x∣B) : (F.factors x).Nodup := by
  obtain ⟨k,hk⟩ := dv
  have xne : x≠0 := by intro h; apply hB; rw [hk,h,Nat.zero_mul]
  have kne : k≠0 := by intro h; apply hB; rw [hk,h,Nat.mul_zero]
  have perm : (F.factors x ++ F.factors k).Perm (F.factors B) := by
    apply F.unique
    · rw [List.prod_append_nat,F.prod xne,F.prod kne,hk]
    · intro q h
      exact (List.mem_append.mp h).elim (fun hx => F.primeFactor hx) (fun hk => F.primeFactor hk)
  exact (List.nodup_append.mp (perm.nodup_iff.mpr nd)).1

private theorem vertex_le {P : List Nat} {p : Nat} (h : p∈P) : p≤P.sum := by
  induction P with
  | nil => cases h
  | cons q P ih =>
    rcases List.mem_cons.mp h with rfl|hp
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hp) (Nat.le_add_left _ _)

/-- Restrict a complete supplier cover to any one label. The selected binary
roots are exactly the sector's seed list with their original multiplicities. -/
theorem selected_cover {P rootsB rootsR ids : List Nat} {children seeds : Nat → List Nat}
    {source : Nat → Supplier} {i : Nat} (inside : i∈ids)
    (nd : P.Nodup) (cover : P.Perm ((rootsB++rootsR)++P.flatMap children))
    (fromB : ∀ q ∈ rootsB, source q = .binary)
    (fromR : ∀ q ∈ rootsR, source q = .repeated)
    (fromP : ∀ p ∈ P, ∀ q ∈ children p, source q = .ordinary p)
    (decreases : ∀ p ∈ P, ∀ q ∈ children p, q<p)
    (inB : ∀ j ∈ ids, ∀ q ∈ seeds j, q∈rootsB)
    (apart : ∀ j ∈ ids, ∀ j' ∈ ids, ∀ q ∈ seeds j, q∈seeds j' → j=j')
    (ndSeeds : (seeds i).Nodup) :
    let tag := owner P.sum source (rootLabel ids seeds)
    let side := fun p => decide (tag p = some i)
    (P.filter side).Perm (seeds i ++ (P.filter side).flatMap children) := by
  let tag := owner P.sum source (rootLabel ids seeds)
  let side := fun p => decide (tag p = some i)
  let roots := rootsB++rootsR
  have rootND : roots.Nodup := (List.nodup_append.mp (cover.nodup_iff.mp nd)).1
  have rootHit (p) : p∈roots.filter side ↔ p∈seeds i := by
    constructor
    · intro h
      obtain ⟨known,on⟩ := List.mem_filter.mp h
      have hit := of_decide_eq_true on
      rcases List.mem_append.mp known with hb|hr
      · have label : rootLabel ids seeds p=some i := by
          simpa only [tag,owner,fromB p hb] using hit
        exact ((rootLabel_iff apart).mp label).2
      · simp only [tag,owner,fromR p hr] at hit
        cases hit
    · intro h
      have hb := inB i inside p h
      refine List.mem_filter.mpr ⟨List.mem_append_left _ hb,decide_eq_true ?_⟩
      change owner P.sum source (rootLabel ids seeds) p = some i
      rw [owner,fromB p hb]
      exact (rootLabel_iff apart).mpr ⟨inside,h⟩
  have filteredND : (roots.filter side).Nodup := List.Pairwise.filter _ rootND
  have matched : (roots.filter side).Perm (seeds i) := by
    apply List.perm_iff_count.mpr
    intro p
    rw [filteredND.count,ndSeeds.count]
    simp only [rootHit]
  have perm := List.filter_append_perm side roots
  have physical := cover.trans (perm.symm.append_right (P.flatMap children))
  have piece := partition_cover (side:=side) physical
    (fun _ h => (List.mem_filter.mp h).2)
    (fun _ h => by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp h).2)
    (fun p hp q hq => by
      have sq := fromP p hp q hq
      have lt := decreases p hp q hq
      have cap := vertex_le hp
      have eq : tag q = tag p := by
        change owner P.sum source (rootLabel ids seeds) q = owner P.sum source (rootLabel ids seeds) p
        rw [owner,sq]
        simp [lt,cap]
      simp only [side,eq])
  exact piece.trans (matched.append_right _)

/-- The actual factors at every eligible odd index satisfy an exact, division-free
Euler identity on their ordinary descendants, all for the same supplier map. -/
theorem identity_for_source (F : Factorization) (prime_gt_one : ∀ p, F.prime p → 1<p)
    {P rootsR : List Nat} {u : Nat} {children : Nat → List Nat} {w v : Nat → Nat}
    (nd : P.Nodup) (cover : P.Perm ((F.factors (4^u+1)++rootsR)++P.flatMap children))
    (decreases : ∀ p ∈ P, ∀ q ∈ children p, q<p)
    (rows : ∀ p ∈ P, p+1=2^(w p)*41^(v p)*(children p).prod)
    (rs : List Nat) (uOdd : u%2=1) (no25 : ¬25∣4^u+1)
    (indices : ∀ r ∈ rs, r%2=1 ∧ 5≤r ∧ r∣u)
    (coprime : ∀ r ∈ rs, ∀ s ∈ rs, r≠s → Nat.gcd r s=1)
    (src : Nat → Supplier) (hb : ∀ q ∈ F.factors (4^u+1), src q = .binary)
    (hr : ∀ q ∈ rootsR, src q = .repeated)
    (hp : ∀ p ∈ P, ∀ q ∈ children p, src q = .ordinary p) :
      let seeds := fun i => F.factors (value i)
      let tag := owner P.sum src (rootLabel (allIds rs) seeds)
      ∀ i ∈ allIds rs,
        let S := P.filter (fun q => decide (tag q = some i))
        value i * num S = 2^(weight w S) * 41^(weight v S) * S.prod := by
  obtain ⟨large,dv,fiveFree,separate⟩ := values rs uOdd no25 indices coprime
  have Bne := Nat.succ_ne_zero (4^u)
  obtain ⟨inB,_,apart,_⟩ := seed_conditions F prime_gt_one Bne (fun _ h => h) value large dv fiveFree separate
  have rootND := (List.nodup_append.mp (List.nodup_append.mp (cover.nodup_iff.mp nd)).1).1
  intro seeds tag i hi
  have localCover := selected_cover hi nd cover hb hr hp decreases inB apart (factors_nodup F Bne rootND (dv i hi))
  have eq := cancel localCover (fun p h => rows p (List.mem_filter.mp h).1)
  rw [F.prod (Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one (large i hi)))] at eq
  exact eq

/-- A complete ordinary cover supplies the parent map for the exact identities. -/
theorem sector_euler (F : Factorization) (prime_gt_one : ∀ p, F.prime p → 1<p)
    {P rootsR : List Nat} {u : Nat} {children : Nat → List Nat} {w v : Nat → Nat}
    (nd : P.Nodup) (cover : P.Perm ((F.factors (4^u+1)++rootsR)++P.flatMap children))
    (decreases : ∀ p ∈ P, ∀ q ∈ children p, q<p)
    (rows : ∀ p ∈ P, p+1=2^(w p)*41^(v p)*(children p).prod)
    (rs : List Nat) (uOdd : u%2=1) (no25 : ¬25∣4^u+1)
    (indices : ∀ r ∈ rs, r%2=1 ∧ 5≤r ∧ r∣u)
    (coprime : ∀ r ∈ rs, ∀ s ∈ rs, r≠s → Nat.gcd r s=1) :
    ∃ src : Nat → Supplier,
      (∀ q ∈ F.factors (4^u+1), src q = .binary) ∧
      (∀ q ∈ rootsR, src q = .repeated) ∧
      (∀ p ∈ P, ∀ q ∈ children p, src q = .ordinary p) ∧
      let seeds := fun i => F.factors (value i)
      let tag := owner P.sum src (rootLabel (allIds rs) seeds)
      ∀ i ∈ allIds rs,
        let S := P.filter (fun q => decide (tag q = some i))
        value i * num S = 2^(weight w S) * 41^(weight v S) * S.prod := by
  obtain ⟨src,hb,hr,hp⟩ := has_supplier nd cover
  exact ⟨src,hb,hr,hp,identity_for_source F prime_gt_one nd cover decreases rows
    rs uOdd no25 indices coprime src hb hr hp⟩

end Repeated41SectorEuler
#print axioms Repeated41SectorEuler.selected_cover
#print axioms Repeated41SectorEuler.sector_euler
