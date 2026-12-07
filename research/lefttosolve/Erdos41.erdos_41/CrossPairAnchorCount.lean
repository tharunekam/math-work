module
prelude
public import CrossPairProgressions
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Data.List.Pairwise
public import Init.Data.Nat.Div.Lemmas

@[expose] public section
namespace Erdos41.CrossPairAnchorCount
open ListTripleBridge CrossPairProgressions

private abbrev Triple := Nat × Nat × Nat

private def Valid (P : Nat → Prop) (total : Nat) (t : Triple) : Prop :=
  P t.1 ∧ P t.2.1 ∧ P t.2.2 ∧ t.1+t.2.1+t.2.2=total

private noncomputable def representative (P : Nat → Prop) (total : Nat) : Triple :=
  letI := Classical.propDecidable
  if h : ∃t, Valid P total t then Classical.choose h else (0,0,0)

private theorem represents {P : Nat → Prop} {total : Nat} (h : ∃t,Valid P total t) :
    Valid P total (representative P total) := by
  unfold representative
  rw [dif_pos h]
  exact Classical.choose_spec h

private theorem support {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀z∈[a,b,c], P z := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

private theorem occupied {P : Nat → Prop} (B : Unique P)
    {a s : Nat} (ha : P a) (hs : InTwo P s) :
    let t := representative P (a+s)
    a=t.1 ∨ a=t.2.1 ∨ a=t.2.2 := by
  obtain ⟨u,v,hu,hv,uv⟩ := hs
  let t := representative P (a+s)
  have old : Valid P (a+s) t := represents ⟨(a,u,v),ha,hu,hv,by change a+u+v=a+s; omega⟩
  obtain ⟨hx,hy,hz,sum⟩ := old
  have p := B [a,u,v] [t.1,t.2.1,t.2.2] (support ha hu hv) (support hx hy hz)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have h := p.mem_iff.mp (show a∈[a,u,v] from .head _)
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using h

private def position (t : Triple) (a : Nat) : Nat :=
  if a=t.1 then 0 else if a=t.2.1 then 1 else 2

private theorem position_small (t : Triple) (a : Nat) : position t a<3 := by
  unfold position
  split <;> first | decide | split <;> decide

private def coordinate (t : Triple) (k : Nat) : Nat :=
  if k=0 then t.1 else if k=1 then t.2.1 else t.2.2

private theorem decode_position {t : Triple} {a : Nat}
    (ha : a=t.1 ∨ a=t.2.1 ∨ a=t.2.2) : coordinate t (position t a)=a := by
  unfold position
  split
  next h => exact h.symm
  next h =>
    split
    next k => exact k.symm
    next k => exact ((ha.resolve_left h).resolve_left k).symm

private theorem position_inj {t : Triple} {a b : Nat}
    (ha : a=t.1 ∨ a=t.2.1 ∨ a=t.2.2) (hb : b=t.1 ∨ b=t.2.1 ∨ b=t.2.2)
    (eq : position t a=position t b) : a=b := by
  exact (decode_position ha).symm.trans ((congrArg (coordinate t) eq).trans (decode_position hb))

private theorem count_codes (n m : Nat) (code : Nat → Nat)
    (bounded : ∀i,i<n → code i<m)
    (inj : ∀i j,i<n → j<n → code i=code j → i=j) : n≤m := by
  let codes := (List.range n).map code
  have distinct : codes.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show (List.range n).Nodup from List.nodup_range)
    intro i j hi hj ne eq
    exact ne (inj i j (List.mem_range.mp hi) (List.mem_range.mp hj) eq)
  have covers : codes ⊆ List.range m := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bounded i (List.mem_range.mp hi))
  simpa only [codes,List.length_range,List.length_map] using distinct.length_le_of_subset covers

/-- Count arbitrary true pair labels in a translated finite interval against
an independent finite window of actual sites. Physical witnesses of a pair
label may lie anywhere in the full infinite set. -/
theorem windows {P : Nat → Prop} (B : Unique P)
    (n m x y H W : Nat) (a s : Nat → Nat)
    (anchors : ∀i,i<n → P (a i) ∧ x≤a i ∧ a i≤x+H)
    (pairs : ∀j,j<m → InTwo P (s j) ∧ y≤s j ∧ s j≤y+W)
    (ia : ∀i j,i<n → j<n → a i=a j → i=j)
    (is : ∀i j,i<m → j<m → s i=s j → i=j) :
    n*m≤3*(H+W+1) := by
  rcases Nat.eq_zero_or_pos m with mz|mp
  · simp [mz]
  
  let anchor (k : Nat) := a (k/m)
  let total (k : Nat) := anchor k+s (k%m)
  let color (k : Nat) := position (representative P (total k)) (anchor k)
  let code (k : Nat) := 3*(total k-(x+y))+color k
  have index (k : Nat) (hk : k<n*m) : k/m<n := (Nat.div_lt_iff_lt_mul mp).mpr hk
  have bounds (k : Nat) (hk : k<n*m) : x+y≤total k ∧ total k≤x+y+(H+W) := by
    obtain ⟨_,al,ah⟩ := anchors _ (index k hk)
    obtain ⟨_,sl,sh⟩ := pairs _ (Nat.mod_lt k mp)
    dsimp only [total,anchor]
    omega
  have colors (k : Nat) : color k<3 := position_small _ _
  apply count_codes (n*m) (3*(H+W+1)) code
  · intro k hk
    have b := bounds k hk
    have c := colors k
    dsimp only [code]
    omega
  · intro k l hk hl eq
    have bk := bounds k hk
    have bl := bounds l hl
    have ck := colors k
    have cl := colors l
    dsimp only [code] at eq
    have equalTotals : total k=total l := by omega
    have equalColors : color k=color l := by omega
    have ak := anchors _ (index k hk)
    have al := anchors _ (index l hl)
    have sk := pairs _ (Nat.mod_lt k mp)
    have sl := pairs _ (Nat.mod_lt l mp)
    have pk := occupied B ak.1 sk.1
    have pl := occupied B al.1 sl.1
    change anchor k=(representative P (total k)).1 ∨
      anchor k=(representative P (total k)).2.1 ∨ anchor k=(representative P (total k)).2.2 at pk
    change anchor l=(representative P (total l)).1 ∨
      anchor l=(representative P (total l)).2.1 ∨ anchor l=(representative P (total l)).2.2 at pl
    dsimp only [color] at equalColors
    rw [equalTotals] at pk equalColors
    have equalAnchors := position_inj pk pl equalColors
    have equalLabels : s (k%m)=s (l%m) := by dsimp only [total] at equalTotals; omega
    have ii := ia _ _ (index k hk) (index l hl) equalAnchors
    have jj := is _ _ (Nat.mod_lt k mp) (Nat.mod_lt l mp) equalLabels
    have kd := Nat.mod_add_div k m
    have ld := Nat.mod_add_div l m
    rw [ii,jj] at kd
    omega

/-- Under a uniform cubic site deadline, every translated W+1-site
physical interval carries at most a constant times (W+1)^(2/3) pair sums. -/
theorem cubic {P : Nat → Prop} (B : Unique P) (D : Nat) (f : Nat → Nat)
    (valid : ∀i,P (f i)) (injective : ∀i j,f i=f j → i=j)
    (deadline : ∀i,f i≤D*(i+1)^3) (m y W : Nat) (s : Nat → Nat)
    (pairs : ∀j,j<m → InTwo P (s j) ∧ y≤s j ∧ s j≤y+W)
    (distinct : ∀i j,i<m → j<m → s i=s j → i=j) :
    m^3 ≤ 343*D*(W+1)^2 := by
  rcases Nat.eq_zero_or_pos m with empty|positive
  · rw [empty]
    exact Nat.zero_le _
  let V := W+1
  have vpos : 0<V := Nat.zero_lt_succ W
  have mV : m≤V := by
    apply count_codes m V (fun j => s j-y)
    · intro i hi
      obtain ⟨_,sl,sh⟩ := pairs i hi
      dsimp only [V]
      omega
    · intro i j hi hj eq
      have a := (pairs i hi).2
      have b := (pairs j hj).2
      exact distinct i j hi hj (by omega)
  let n := (6*V)/m+1
  have rankLo : 6*V<n*m := by
    have dec := Nat.mod_add_div (6*V) m
    have rem := Nat.mod_lt (6*V) positive
    dsimp only [n]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm ((6*V)/m) m]
    omega
  have rankHi : n*m≤7*V := by
    have dec := Nat.mod_add_div (6*V) m
    dsimp only [n]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm ((6*V)/m) m]
    omega
  have sites (i : Nat) (hi : i<n) : P (f i) ∧ 0≤f i ∧ f i≤0+D*n^3 := by
    have mono := Nat.mul_le_mul_left D (Nat.pow_le_pow_left (Nat.succ_le_of_lt hi) 3)
    exact ⟨valid i,Nat.zero_le _,by simpa only [Nat.zero_add] using (Nat.le_trans (deadline i) mono)⟩
  have cap := windows B n m 0 y (D*n^3) W f s sites pairs
    (fun i j _ _ h => injective i j h) distinct
  have k : V≤D*n^3 := by dsimp only [V] at rankLo ⊢; omega
  have first := Nat.mul_le_mul_right (m^3) k
  have last := Nat.mul_le_mul_left D (Nat.pow_le_pow_left rankHi 3)
  have all : V*m^3≤V*(343*D*V^2) := calc
    V*m^3 ≤ D*n^3*m^3 := first
    _ = D*(n*m)^3 := by rw [Nat.mul_pow]; simp only [Nat.mul_comm,Nat.mul_left_comm]
    _ ≤ D*(7*V)^3 := last
    _ = V*(343*D*V^2) := by
      rw [Nat.mul_pow]
      change D*(343*V^3)=V*(343*D*V^2)
      rw [show V^3=V^2*V from Nat.pow_succ V 2]
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_left all vpos

end Erdos41.CrossPairAnchorCount
#print axioms Erdos41.CrossPairAnchorCount.windows
#print axioms Erdos41.CrossPairAnchorCount.cubic
