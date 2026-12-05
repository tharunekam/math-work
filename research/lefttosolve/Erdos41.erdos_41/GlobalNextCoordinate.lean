module
prelude
public import GlobalUnique10
public import GlobalUnique9

@[expose] public section
namespace Erdos41.GlobalNextCoordinate

/-- A one-step empty frontier proves a lower bound for every new element of
every ambient B₃ extension of the row. -/
theorem next_lower {P : Nat → Prop} (hp : PrefixTransplant.B3 P) (row : List Nat) (v x : Nat)
    (cert : FrontierCandidates.empty (fun _ => v-1) 1 row.length row.reverse=true)
    (supported : PrefixTransplant.Supported P row) (above : ∀a∈row,a<x) (present : P x) :
    v≤x := by
  apply Nat.le_of_not_lt
  intro lt
  apply FrontierCandidates.refutes hp (fun _ => v-1) 1 row.length row.reverse [x] cert
    (fun a ha => supported a (by simpa using ha))
    (fun a ha => List.mem_singleton.mp ha ▸ present) rfl
  exact ⟨fun a ha => above a (by simpa using ha),by change x≤v-1; omega,trivial⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 700000000
set_option exponentiation.threshold 32768

theorem low9 {P : Nat → Prop} (hp : PrefixTransplant.B3 P) (x : Nat)
    (rp : PrefixTransplant.Supported P GlobalRankUpper.row9)
    (above : ∀a∈GlobalRankUpper.row9,a<x) (present : P x) : 525≤x :=
  next_lower hp _ 525 x (by decide +kernel) rp above present

theorem low10 {P : Nat → Prop} (hp : PrefixTransplant.B3 P) (x : Nat)
    (rp : PrefixTransplant.Supported P GlobalRankUpper.row10)
    (above : ∀a∈GlobalRankUpper.row10,a<x) (present : P x) : 806≤x :=
  next_lower hp _ 806 x (by decide +kernel) rp above present

theorem low11 {P : Nat → Prop} (hp : PrefixTransplant.B3 P) (x : Nat)
    (rp : PrefixTransplant.Supported P GlobalRankUpper.row11)
    (above : ∀a∈GlobalRankUpper.row11,a<x) (present : P x) : 1090≤x :=
  next_lower hp _ 1090 x (by decide +kernel) rp above present

theorem attained9 : GlobalCubicCertificate.Attains (GlobalRankUpper.row9++[525]) 10 525 1000 9 :=
  ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩

theorem attained10 : GlobalCubicCertificate.Attains (GlobalRankUpper.row10++[806]) 11 806 1331 10 :=
  ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩

theorem attained11 : GlobalCubicCertificate.Attains (GlobalRankUpper.row11++[1090]) 12 1090 1728 11 :=
  ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩

/-- A unique sharp prefix and its least possible continuation give a
universal jump for every row that preserves the sharp prefix bound. -/
theorem jump_of_unique (n p q M : Nat) (r : List Nat)
    (unique : ∀g : Fin n → Nat, (∀i j,i<j → g i<g j) →
      PrefixTransplant.B3 (fun a => ∃i,g i=a) →
      (∀i,q*g i≤p*(i.val+1)^3) → List.ofFn g=r)
    (next : ∀{P : Nat → Prop},PrefixTransplant.B3 P → ∀x,PrefixTransplant.Supported P r →
      (∀a∈r,a<x) → P x → M≤x)
    (f : Fin (n+1) → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (prefixBound : ∀i : Fin n,q*f i.castSucc≤p*(i.val+1)^3) : M≤f (Fin.last n) := by
  let g := fun i : Fin n => f i.castSucc
  have grows (i j : Fin n) (h : i<j) : g i<g j := strict i.castSucc j.castSucc h
  have sub (a : Nat) (ha : ∃i,g i=a) : ∃j,f j=a := by
    obtain ⟨i,rfl⟩ := ha
    exact ⟨i.castSucc,rfl⟩
  have b3 : PrefixTransplant.B3 (fun a => ∃i,g i=a) := by
    intro u v hu hv
    exact valid u v (fun a ha => sub a (hu a ha)) (fun a ha => sub a (hv a ha))
  have shape := unique g grows b3 prefixBound
  have old (a : Nat) (ha : a∈r) : ∃i,g i=a := by
    rw [← shape] at ha
    exact List.mem_ofFn.mp ha
  apply next valid _ (fun a ha => sub a (old a ha)) _ ⟨_,rfl⟩
  intro a ha
  obtain ⟨i,rfl⟩ := old a ha
  exact strict i.castSucc (Fin.last n) i.isLt

theorem rank9_jump (f : Fin 10 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (prefixBound : ∀i : Fin 9,729*f i.castSucc≤278*(i.val+1)^3) : 525≤f ⟨9,by decide⟩ :=
  jump_of_unique 9 278 729 525 GlobalRankUpper.row9 GlobalRank9.unique low9 f strict valid prefixBound

/-- For any eleven-term row, preserving the globally sharp ten-term bound
forces its eleventh entry to jump to at least 806. -/
theorem rank10_jump (f : Fin 11 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (firstTen : ∀i : Fin 10,512*f i.castSucc≤215*(i.val+1)^3) : 806≤f ⟨10,by decide⟩ :=
  jump_of_unique 10 215 512 806 GlobalRankUpper.row10 GlobalRank10.unique low10 f strict valid firstTen

/-- The first representable ratio above the old prefix bound forces a
strict gap as soon as the last term falls below its forced extension. -/
theorem prefix_gap_of_jump (n p q a b M : Nat) (positive : 0<b) (f : Fin (n+1) → Nat)
    (convert : ∀i : Fin n,q*((a*(i.val+1)^3-1)/b)≤p*(i.val+1)^3)
    (jump : (∀i : Fin n,q*f i.castSucc≤p*(i.val+1)^3) → M≤f (Fin.last n))
    (small : f (Fin.last n)<M) :
    ∃i : Fin n,a*(i.val+1)^3≤b*f i.castSucc := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt small (jump ?_)
  intro i
  have lt := Nat.lt_of_not_ge (fun h => no ⟨i,h⟩)
  have point : f i.castSucc≤(a*(i.val+1)^3-1)/b := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.mul_comm]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ point) (convert i)

/-- An optimal ten-term row already exceeds the best nine-term ratio on
one of its first nine coordinates. -/
theorem rank10_prefix_gap (f : Fin 10 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (fast : ∀i,512*f i≤215*(i.val+1)^3) :
    ∃i : Fin 9,131*(i.val+1)^3≤343*f i.castSucc := by
  apply prefix_gap_of_jump 9 278 729 131 343 525 (by decide) f (by decide) (rank9_jump f strict valid)
  have cap : 512*f (Fin.last 9)≤215000 := by exact fast (Fin.last 9)
  omega

/-- Every row with the known attainable eleven-term upper bound must
already have ratio at least 21/50 among its first ten coordinates. -/
theorem rank11_prefix_gap (f : Fin 11 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (fast : ∀i,256*f i≤119*(i.val+1)^3) :
    ∃i : Fin 10,21*(i.val+1)^3≤50*f i.castSucc := by
  apply prefix_gap_of_jump 10 215 512 21 50 806 (by decide) f (by decide) (rank10_jump f strict valid)
  have cap : 256*f (Fin.last 10)≤158389 := by exact fast (Fin.last 10)
  omega

/-- A global eleven-term lower bound from rank-ten uniqueness alone. -/
theorem rank11_gap (f : Fin 11 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a)) :
    ∃i,21*(i.val+1)^3≤50*f i := by
  apply Classical.byContradiction
  intro no
  have caps (i : Fin 11) : f i≤(21*(i.val+1)^3-1)/50 := by
    have lt := Nat.lt_of_not_ge (fun h => no ⟨i,h⟩)
    apply (Nat.le_div_iff_mul_le (by decide : 0<50)).mpr
    rw [Nat.mul_comm]
    omega
  have conversion : ∀i : Fin 10, 512*((21*(i.val+1)^3-1)/50)≤215*(i.val+1)^3 := by decide
  have jump := rank10_jump f strict valid (fun i => Nat.le_trans
    (Nat.mul_le_mul_left 512 (caps i.castSucc)) (conversion i))
  have small : f ⟨10,by decide⟩≤559 := by simpa using caps ⟨10,by decide⟩
  omega

end Erdos41.GlobalNextCoordinate
#print axioms Erdos41.GlobalNextCoordinate.low9
#print axioms Erdos41.GlobalNextCoordinate.low10
#print axioms Erdos41.GlobalNextCoordinate.low11
#print axioms Erdos41.GlobalNextCoordinate.attained9
#print axioms Erdos41.GlobalNextCoordinate.attained10
#print axioms Erdos41.GlobalNextCoordinate.attained11
#print axioms Erdos41.GlobalNextCoordinate.rank10_jump
#print axioms Erdos41.GlobalNextCoordinate.rank11_gap
#print axioms Erdos41.GlobalNextCoordinate.rank10_prefix_gap
#print axioms Erdos41.GlobalNextCoordinate.rank11_prefix_gap

