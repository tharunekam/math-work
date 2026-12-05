import TraceSaturation
import TraceBudget

/-! At the H2 boundary, five distinct (p−1)-traces cannot constrain a unique
physical two-exterior face. Its inside (p−2)-trace has only three parents in T. -/
namespace W112.TraceExceptional
open OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies W112.TraceSaturation

private theorem parent_cap {m p : ℕ} {R T : Face m} {S : Family m} (_hp : 2≤p)
    (dt : T.card=p+1) (dr : R.card+2=p) (rt : R⊆T)
    (bounds : ∀ e∈S,R⊆e ∧ e⊆T ∧ e.card=p-1) : S.card≤3 := by
  classical
  have maps : Set.MapsTo (fun e : Face m => e \ R) (↑S : Set (Face m))
      (↑((T \ R).powersetCard 1) : Set (Face m)) := by
    intro e he
    obtain ⟨re,et,de⟩ := bounds e he
    refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
    · intro x hx
      obtain ⟨xe,nr⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨et xe,nr⟩
    · rw [Finset.card_sdiff_of_subset re,de]
      omega
  have inj : Set.InjOn (fun e : Face m => e \ R) (↑S : Set (Face m)) := by
    intro e he f hf eq
    change e \ R = f \ R at eq
    ext x
    by_cases xr : x∈R
    · exact ⟨fun _ => (bounds f hf).1 xr,fun _ => (bounds e he).1 xr⟩
    · have iff : x∈e \ R ↔ x∈f \ R := by rw [eq]
      simpa [xr] using iff
  have card := Finset.card_le_card_of_injOn _ maps inj
  rw [Finset.card_powersetCard,Nat.choose_one_right,Finset.card_sdiff_of_subset rt,dt] at card
  omega

/-- A unique actual (v,w)-face cannot serve two disjoint exterior labels
carrying at least five total traces. This eliminates the exceptional larger
label in the equality classification. -/
theorem no_disjoint_five {m p : ℕ} {M : Family m} {T : Face m} {v w : Fin m}
    (hp : 2≤p) (dt : T.card=p+1) (degrees : ∀ s∈M,s.card=p)
    (stop : Stopping M) (vt : v∉T) (wt : w∉T) (vw : v≠w)
    (actual : {v,w}∈pairs M T)
    (uniquePair : Set.InjOn (fun s : Face m => s \ T)
      (↑(M.filter (fun s => (s \ T).card=2)) : Set (Face m)))
    (apart : Disjoint (traces M p T v) (traces M p T w))
    (large : 5≤(traces M p T v).card+(traces M p T w).card) : False := by
  classical
  obtain ⟨s,se,foot⟩ := Finset.mem_image.mp actual
  obtain ⟨sm,extTwo⟩ := Finset.mem_filter.mp se
  have Rsize : (s ∩ T).card+2=p := by
    have q := Finset.card_sdiff_add_card_inter s T
    rw [extTwo,degrees s sm] at q
    omega
  have same (t : Face m) (tm : t∈M) (tf : t \ T={v,w}) : t=s := by
    have te : t∈M.filter (fun q => (q \ T).card=2) := Finset.mem_filter.mpr
      ⟨tm,by rw [tf,Finset.card_pair vw]⟩
    exact uniquePair te se (tf.trans foot.symm)
  have both (r : Face m) (hr : r∈traces M p T v ∪ traces M p T w) :
      s∩T⊆r ∧ r⊆T ∧ r.card=p-1 := by
    rcases Finset.mem_union.mp hr with left|right
    · have absent := fun h => Finset.disjoint_left.mp apart left h
      obtain ⟨t,tm,tf,inside⟩ := exchange_witness (by omega) degrees stop vt wt vw left absent
      exact ⟨same t tm tf ▸ inside,Finset.mem_powersetCard.mp (Finset.mem_filter.mp left).1⟩
    · have absent := fun h => Finset.disjoint_left.mp apart h right
      obtain ⟨t,tm,tf,inside⟩ := exchange_witness (by omega) degrees stop wt vt vw.symm right absent
      rw [Finset.pair_comm w v] at tf
      exact ⟨same t tm tf ▸ inside,Finset.mem_powersetCard.mp (Finset.mem_filter.mp right).1⟩
  have bound := parent_cap hp dt Rsize Finset.inter_subset_right both
  rw [Finset.card_union_of_disjoint apart] at bound
  omega

end W112.TraceExceptional
