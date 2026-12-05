module
prelude
public import StretchMultiscale

@[expose] public section
namespace Erdos41.StretchDyadic
open CrossingHorizon WideDyadicHarmonic StretchFamilies StretchPartition StretchMultiscale
open StretchBlockAverages

def one (u j : Nat) : Scale := (2^(u-j),4^j)
def windows (u b : Nat) := (List.range (b+1)).map (one u)
def right (u : Nat) := 2^u*2^u

theorem mem {u b : Nat} {w : Scale} : w∈windows u b ↔ ∃j,j≤b ∧ one u j=w := by
  rw [windows,List.mem_map]
  constructor
  · rintro ⟨j,h,eq⟩; exact ⟨j,Nat.le_of_lt_succ (List.mem_range.mp h),eq⟩
  · rintro ⟨j,h,eq⟩; exact ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le h),eq⟩

theorem nd (u b : Nat) : (windows u b).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro a d _ _ ne eq
  exact ne ((Nat.pow_right_inj (by decide : 1<4)).mp (congrArg Prod.snd eq))

private theorem separated_powers {a b : Nat} (lt : a<b) : 2*2^a≤2^b := by
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤b by omega)
  rwa [Nat.pow_succ,Nat.mul_comm (2^a) 2] at bound

theorem no_overlap (u b : Nat) (bu : b≤u) : disjoint (windows u b) := by
  intro a ha d hd ne i al ah dl dh
  obtain ⟨s,sb,rfl⟩ := mem.mp ha
  obtain ⟨t,tb,rfl⟩ := mem.mp hd
  have diff : s≠t := fun eq => ne (eq ▸ rfl)
  change 2^(u-s)≤i at al; change i<2*2^(u-s) at ah
  change 2^(u-t)≤i at dl; change i<2*2^(u-t) at dh
  by_cases lt : s<t
  · have gap := separated_powers (show u-t<u-s by omega); omega
  · have gap := separated_powers (show u-s<u-t by omega); omega

theorem range_power (q b : Nat) : measure (List.range (b+1)) (fun j => q^j)=powerSum q b := by
  induction b with
  | zero => simp [WideDyadicHarmonic.measure,powerSum]
  | succ b ih =>
    rw [List.range_succ,StretchSums.append,ih]
    change powerSum q b+(q^(b+1)+0)=powerSum q b+q^(b+1)
    rw [Nat.add_zero]

theorem data (u b : Nat) (short : 3*b≤u) :
    (∀w∈windows u b,w.1*w.1*w.2=right u) ∧
    measure (windows u b) (fun w => w.2*w.2*w.1)≤2*right u ∧
    measure (windows u b) (fun w => w.2*w.1)≤2*right u := by
  have bu : b≤u := by omega
  have all (j : Nat) (hj : j∈List.range (b+1)) := geometry u j (by have := List.mem_range.mp hj; omega)
  have square : measure (windows u b) (fun w => w.2*w.2*w.1)=2^u*powerSum 8 b := by
    rw [windows,StretchSums.map]
    have eq := measure_congr (List.range (b+1)) (fun j => (one u j).2*(one u j).2*(one u j).1)
      (fun j => 2^u*8^j) (fun j hj => (all j hj).2.2)
    rw [eq,measure_mul,range_power]
  have lin : measure (windows u b) (fun w => w.2*w.1)=2^u*powerSum 2 b := by
    rw [windows,StretchSums.map]
    have eq := measure_congr (List.range (b+1)) (fun j => (one u j).2*(one u j).1)
      (fun j => 2^u*2^j) (fun j hj => (all j hj).2.1)
    rw [eq,measure_mul,range_power]
  have bounds := rounding u b short
  refine ⟨?_,square ▸ bounds.2,lin ▸ bounds.1⟩
  intro w hw
  obtain ⟨j,jb,rfl⟩ := mem.mp hw
  exact (geometry u j (by omega)).1

/-- Every consecutive interval of dyadic exponents [u-b,u] with 3b≤u
has uniformly bounded inverse large-gap count, with explicitly rounded
weights that dominate the real reciprocals after division by 2^(2u). -/
theorem inverse_window (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d K : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (u b : Nat) (short : 3*b≤u) :
    measure (windows u b) (fun w => credit (right u) (number f K w))≤131072*d*(K+1)*right u := by
  obtain ⟨vol,sq,lin⟩ := data u b short
  exact upper f inc valid dp (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    cap _ (nd _ _) (no_overlap _ _ (by omega)) vol sq lin

theorem few_window (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d K : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (u b : Nat) (short : 3*b≤u) (p : Nat) :
    (CubicDeletionBox.pick (fun w => number f K w≤p) (windows u b)).length≤131072*d*(K+1)*(p+1) := by
  obtain ⟨vol,sq,lin⟩ := data u b short
  exact few f inc valid dp (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    cap _ (nd _ _) (no_overlap _ _ (by omega)) vol sq lin p

end Erdos41.StretchDyadic
#print axioms Erdos41.StretchDyadic.inverse_window
#print axioms Erdos41.StretchDyadic.few_window
