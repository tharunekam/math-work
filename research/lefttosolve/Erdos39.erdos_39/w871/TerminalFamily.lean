prelude
import TerminalChain
import LiftedPrime
import Init.Omega
import Init.RCases

namespace Erdos39.TerminalFamily
open Arc123Arithmetic TerminalChain TwoLiftGap ArcOriginSelection

/-- Each selected physical rank uses a class from the starting inventory
and has its low digit below the common slope. -/
theorem rank_data {i pool bs last} (walk : Chain i pool bs last) :
    ∀ b ∈ bs, ∀ r ∈ b.ranks, r<2*p ∧ low p b.origin r<(c:Int) ∧ r%p ∈ pool := by
  induction walk with
  | stop pool => intro b hb; exact False.elim (List.not_mem_nil hb)
  | @next i pool b tail bs last hs _ ih =>
    obtain ⟨_,_,_,hsel,_,_,_,hm⟩ := hs
    intro d hd r hr
    rcases List.mem_cons.mp hd with rfl|hd
    · obtain ⟨hlt,hpool,hlow⟩ := hsel r hr
      have hw : width i≤c := Nat.min_le_left _ _
      exact ⟨hlt,by omega,hpool⟩
    · obtain ⟨hlt,hlow,htail⟩ := ih d hd r hr
      exact ⟨hlt,hlow,((hm _).mp htail).1⟩

/-- Equal residue classes cannot belong to different blocks. -/
theorem class_exclusive {i pool bs last} (walk : Chain i pool bs last) :
    ∀ b ∈ bs, ∀ d ∈ bs, ∀ r ∈ b.ranks, ∀ s ∈ d.ranks, r%p=s%p → b=d := by
  induction walk with
  | stop pool => intro b hb; exact False.elim (List.not_mem_nil hb)
  | @next i pool b tail bs last hs walk ih =>
    obtain ⟨_,_,_,_,_,_,_,hm⟩ := hs
    intro f hf g hg r hr s hs he
    rcases List.mem_cons.mp hf with feq|ftail
    · subst f
      rcases List.mem_cons.mp hg with geq|gtail
      · exact geq.symm
      · have ht := (rank_data walk g gtail s hs).2.2
        exact False.elim (((hm _).mp ht).2 r hr he)
    · rcases List.mem_cons.mp hg with geq|gtail
      · subst g
        have ht := (rank_data walk f ftail r hr).2.2
        exact False.elim (((hm _).mp ht).2 s hs he.symm)
      · exact ih f ftail g gtail r hr s hs he

/-- A positive difference in any terminal block recovers both physical ranks
and the block itself, for the actual certified prime and slope. -/
theorem difference_unique {i pool bs last} (walk : Chain i pool bs last)
    {b d : Block} (hb : b ∈ bs) (hd : d ∈ bs) {r s a z : Nat}
    (hr : r ∈ b.ranks) (hs : s ∈ b.ranks) (ha : a ∈ d.ranks) (hz : z ∈ d.ranks)
    (hpos : s<r)
    (he : mark c p b.origin r-mark c p b.origin s = mark c p d.origin a-mark c p d.origin z) :
    b=d ∧ r=a ∧ s=z := by
  let idx := {v : Block // v ∈ bs}
  let orig := fun v : idx => (v.val.origin:Int)
  let chosen := fun (v : idx) (x : Int) => ∃ t : Nat, t ∈ v.val.ranks ∧ (t:Int)=x
  have bounds {v : idx} {x : Int} : chosen v x → 0≤x ∧ x<2*(775000000000019:Int) := by
    rintro ⟨t,ht,rfl⟩
    have h : t<1550000000000038 := (rank_data walk v.val v.property t ht).1
    omega
  have digits {v : idx} {x : Int} : chosen v x → low 775000000000019 (orig v) x<376000000000000 := by
    rintro ⟨t,ht,rfl⟩
    exact (rank_data walk v.val v.property t ht).2.1
  have unique {v w : idx} {x y : Int} (hx : chosen v x) (hy : chosen w y)
      (heq : x%(775000000000019:Int)=y%(775000000000019:Int)) : v=w := by
    obtain ⟨j,hj,rfl⟩ := hx
    obtain ⟨k,hk,rfl⟩ := hy
    change (j:Int)%(p:Int)=(k:Int)%(p:Int) at heq
    rw [Int.ofNat_mod_ofNat,Int.ofNat_mod_ofNat] at heq
    apply Subtype.ext
    exact class_exclusive walk v.val v.property w.val w.property j hj k hk (Int.ofNat_inj.mp heq)
  let v : idx := ⟨b,hb⟩
  let w : idx := ⟨d,hd⟩
  obtain ⟨hv,hr',hs'⟩ := LiftedPrime.actual_pair_unique (B:=idx) orig chosen
    bounds digits unique (k:=v) (l:=w) (i:=(r:Int)) (j:=(s:Int)) (a:=(a:Int)) (b:=(z:Int))
    ⟨r,hr,rfl⟩ ⟨s,hs,rfl⟩ ⟨a,ha,rfl⟩ ⟨z,hz,rfl⟩ (by omega) he
  exact ⟨congrArg Subtype.val hv,by omega,by omega⟩

private theorem range_mem {i N : Nat} : i ∈ originList N ↔ i < N := by
  induction N with
  | zero => simp [originList]
  | succ N ih =>
    simp only [originList, List.mem_cons, ih]
    omega

private theorem range_nodup (N : Nat) : (originList N).Nodup := by
  induction N with
  | zero => exact List.nodup_nil
  | succ N ih => exact List.nodup_cons.mpr ⟨fun hm => (Nat.lt_irrefl _ (range_mem.mp hm)), ih⟩

/-- Even without a specified prefix one obtains a concrete starting pool
and one joint 25-block terminal construction. -/
theorem exists_family :
    ∃ bs last, Chain 0 (originList 774797628489712) bs last ∧
      bs.length=25 ∧ last.length=32799248006395 := by
  apply terminal_family _ (range_nodup _)
  · intro x hx
    have h := range_mem.mp hx
    have hp : 774797628489712 < p := by decide
    omega
  · exact originList_length _

end Erdos39.TerminalFamily
