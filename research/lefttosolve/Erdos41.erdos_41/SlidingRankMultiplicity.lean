module
prelude
public import SlidingWindowBudget

@[expose] public section
namespace Erdos41.SlidingRankMultiplicity
open CrossingBoxes CrossingHorizon StretchFamilies StretchDyadic SlidingStretchLocal SlidingWindowBudget
open CubicDeletionBox (pick pick_mem pick_nodup)

noncomputable def rare (f : Nat → Nat) (K p J : Nat) :=
  pick (fun v => J≤v ∧ ∃b,SlidingStretchLocal.count f K (2^v) b≤p) (List.range (2*J+1))

theorem spec {f : Nat → Nat} {K p J v : Nat} : v∈rare f K p J ↔
    J≤v ∧ v≤2*J ∧ ∃b,SlidingStretchLocal.count f K (2^v) b≤p := by
  rw [rare,pick_mem,List.mem_range]
  constructor
  · rintro ⟨top,lo,w⟩; exact ⟨lo,by omega,w⟩
  · rintro ⟨lo,top,w⟩; exact ⟨by omega,lo,w⟩

/-- Uniform in window placement. Except for a bounded number of dyadic
exponents J≤v≤2J, every length-2^v sliding rank window, at every starting
rank, has more than p gaps strictly larger than K·2^(2v). -/
theorem count (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (K J p : Nat) :
    (rare f K p J).length≤2097152*d*(p+1)*(K+1) := by
  let P := p+1
  let D := d*P
  have pp : 0<P := Nat.succ_pos _
  have dpos : 0<D := Nat.mul_pos dp pp
  have pD : P≤D := Nat.le_mul_of_pos_left _ dp
  have target : 2097152*d*(p+1)*(K+1)=2097152*D*(K+1) := by dsimp [D,P]; ac_rfl
  rw [target]
  by_cases small : J≤8192*D
  · have nd : (rare f K p J).Nodup := pick_nodup _ List.nodup_range
    have bound := nd.length_le_of_subset (l₂:=List.range (2*J+1)) (fun _ h => (pick_mem.mp h).1)
    rw [List.length_range] at bound
    have end_ := Nat.le_mul_of_pos_right (2097152*D) (Nat.succ_pos K)
    exact Nat.le_trans (by omega : (rare f K p J).length≤2097152*D) end_
  let B := J/4+1
  let U := fun c => J+(c+1)*B
  let bucket := fun v => (v-J)/B
  have bp : 0<B := Nat.succ_pos _
  have rem := Nat.mod_add_div J 4
  have remSmall := Nat.mod_lt J (by decide : 0<4)
  have jB : J<4*B := by dsimp [B]; omega
  have short : 2*B≤J := by dsimp [B]; omega
  have gap : 256*P≤J-2*B := by dsimp [B]; omega
  have powcap : 4096*d*P≤2^J := by
    have norm : 4096*d*P=4096*D := by dsimp [D]; ac_rfl
    have enough := Nat.lt_pow_self (n:=J) (a:=2) (by decide)
    rw [norm]; omega
  have powOffset : 256*P*4^B≤2^J := by
    have step := Nat.le_trans gap (Nat.le_of_lt (Nat.lt_pow_self (n:=J-2*B) (a:=2) (by decide)))
    have paid := Nat.mul_le_mul_right (4^B) step
    have eq : 4^B=2^(2*B) := by rw [Nat.pow_mul]
    rw [eq,←Nat.pow_add,show J-2*B+2*B=J by omega] at paid
    rw [eq]; exact paid
  have position (v : Nat) (lo : J≤v) (hi : v≤2*J) :
      bucket v<4 ∧ v≤U (bucket v) ∧ U (bucket v)-v≤B := by
    let c := bucket v
    have q := Nat.mod_add_div (v-J) B
    change (v-J)%B+B*c=v-J at q
    have r := Nat.mod_lt (v-J) bp
    have tag : c<4 := (Nat.div_lt_iff_lt_mul bp).2 (by omega)
    have eq : U c=J+B*c+B := by dsimp only [U]; rw [Nat.succ_mul,Nat.mul_comm c B]; omega
    change c<4 ∧ v≤U c ∧ U c-v≤B
    rw [eq]; omega
  let ys := fun c => windowsWithFew f K P (U c) B
  let dst := family (List.range 4) ys
  let code := fun v => (bucket v,one (U (bucket v)) (U (bucket v)-v))
  have power (v : Nat) (hv : v∈rare f K p J) : (code v).2.1=2^v := by
    obtain ⟨lo,hi,_⟩ := spec.mp hv
    have up := (position v lo hi).2.1
    change 2^(U (bucket v)-(U (bucket v)-v))=2^v
    rw [show U (bucket v)-(U (bucket v)-v)=v by omega]
  have inDest (v : Nat) (hv : v∈rare f K p J) : code v∈dst := by
    obtain ⟨lo,hi,b,hit⟩ := spec.mp hv
    obtain ⟨tag,_,bounds⟩ := position v lo hi
    apply mem_family.mpr
    refine ⟨List.mem_range.mpr tag,pick_mem.mpr ⟨mem.mpr ⟨_,bounds,rfl⟩,b,?_⟩⟩
    change SlidingStretchLocal.count f K (code v).2.1 b<P
    rw [power v hv]; dsimp [P]; omega
  have inject := CubicDeletionCode.injection (rare f K p J) dst code (pick_nodup _ List.nodup_range) inDest
    (fun v t hv ht eq => by
      have same := congrArg (fun z : Nat×Scale => z.2.1) eq
      change (code v).2.1=(code t).2.1 at same
      rw [power v hv,power t ht] at same
      exact (Nat.pow_right_inj (by decide : 1<2)).mp same)
  let cost := 524288*d*P*(K+1)
  have pay (c : Nat) : (ys c).length≤cost := by
    have eq : U c=J+c*B+B := by dsimp only [U]; rw [Nat.succ_mul]; omega
    have order : J≤U c-B := by rw [eq]; omega
    have size := Nat.pow_le_pow_right (by decide : 0<2) order
    exact piece f inc valid dp pp cap (U c) B (by rw [eq]; omega)
      (Nat.le_trans powcap size) (Nat.le_trans powOffset size)
  have total (ls : List Nat) : WideDyadicHarmonic.measure ls (fun c => (ys c).length)≤ls.length*cost := by
    induction ls with
    | nil => simp [WideDyadicHarmonic.measure]
    | cons c ls ih =>
      change (ys c).length+WideDyadicHarmonic.measure ls _≤(ls.length+1)*cost
      have current := pay c
      rw [Nat.succ_mul]; omega
  have len : dst.length≤4*cost := by
    rw [WideDyadicHarmonic.family_measure]
    simpa only [List.length_range] using total (List.range 4)
  have coef : 4*cost=2097152*D*(K+1) := by dsimp [cost,D]; grind only
  rw [coef] at len
  exact Nat.le_trans inject len

end Erdos41.SlidingRankMultiplicity
#print axioms Erdos41.SlidingRankMultiplicity.count
