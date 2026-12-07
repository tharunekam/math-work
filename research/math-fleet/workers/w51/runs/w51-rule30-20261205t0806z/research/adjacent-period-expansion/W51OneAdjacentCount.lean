import W51FirstAdjacent
import W51MixedObservations
import W51IsolatedOccupancy

namespace W51.OneAdjacentCount
open W51.AllIsolatedPhases (off Hits Clears clears_iff)
open W51.FirstAdjacent (double rotated_white_pair neighbor_ne)
open W51.ForcedPrefixes (pad encode)
open W51.ForcedHalf (simulate)
open W51.IsolatedOccupancy (Column split join split_join join_split time_mod)

private abbrev Row (m p : Nat) := Fin (m*p) → Bool
private abbrev outside {p : Nat} (r j : Fin p) := j.val≠r.val ∧ j.val≠(r.val+1)%p
private abbrev Other {p : Nat} (r : Fin p) := {j : Fin p // outside r j}
private abbrev Data (m : Nat) {p : Nat} (r : Fin p) := Other r → Column m

private def chooseDrive (p r t : Nat) := if double p r t then double p r else off

private noncomputable def coding (m p r : Nat) : Row m p ≃ Row m p :=
  let d : W51.MixedObservations.Protocol (m*p) := fun i _ => chooseDrive p r i.val
  Equiv.ofBijective (W51.MixedObservations.observation d)
    (W51.MixedObservations.bijective d (fun _ _ _ _ => rfl))

private theorem on {m p : Nat} (r j : Fin p) (i : Fin m) (a : Row m p) (marked : ¬outside r j) :
    split (coding m p r.val a) j i=
      encode (double p r.val) (m*p) a (finProdFinEquiv (i,j)) := by
  let t := finProdFinEquiv (i,j)
  have yes : double p r.val t.val=true := by
    apply decide_eq_true
    rw [time_mod j i]
    unfold outside at marked
    tauto
  change simulate (chooseDrive p r.val t.val) (pad a) t.val 0=simulate (double p r.val) (pad a) t.val 0
  simp only [chooseDrive,yes,if_true]

private theorem off_read {m p : Nat} (r : Fin p) (j : Other r) (a : Row m p) :
    split (coding m p r.val a) j.val=split (encode off (m*p) a) j.val := by
  funext i
  let t := finProdFinEquiv (i,j.val)
  have no : double p r.val t.val=false := by
    apply decide_eq_false
    rw [time_mod j.val i]
    exact not_or.mpr j.property
  change simulate (chooseDrive p r.val t.val) (pad a) t.val 0=simulate off (pad a) t.val 0
  simp only [chooseDrive,no,Bool.false_eq_true,if_false]

private def predicted {m p : Nat} (r j : Fin p) (i : Fin m) :=
  !(double p r.val ((finProdFinEquiv (i,j)).val+1))

private def format {m p : Nat} (r : Fin p) (v : Row m p) :=
  (∀ j : Fin p, ¬outside r j → ∀ i : Fin m, split v j i=predicted r j i) ∧
    ∀ j : Other r, split v j.val≠fun _ => true

private theorem safe_iff (m p : Nat) (r : Fin p) (a : Row m p) :
    ¬Hits (double p r.val) (pad a) (m*p) ↔
      ∀ j : Fin p, ¬outside r j → ∀ i : Fin m,split (coding m p r.val a) j i=predicted r j i := by
  constructor
  · intro safe j marked i
    let t := finProdFinEquiv (i,j)
    have active : double p r.val t.val=true := by
      apply decide_eq_true
      rw [time_mod j i]
      unfold outside at marked
      tauto
    have ne : encode (double p r.val) (m*p) a t≠double p r.val (t.val+1) :=
      fun e => safe ⟨t.val,t.isLt,active,e⟩
    rw [on r j i a marked]
    change encode (double p r.val) (m*p) a t=(!double p r.val (t.val+1))
    cases read : encode (double p r.val) (m*p) a t <;>
      cases b : double p r.val (t.val+1) <;> simp_all
  · rintro all ⟨t,inside,active,hit⟩
    let u : Fin (m*p) := ⟨t,inside⟩
    let x : Fin m × Fin p := finProdFinEquiv.symm u
    have eq : finProdFinEquiv (x.1,x.2)=u := finProdFinEquiv.apply_symm_apply u
    have idx : t%p=x.2.val := rfl
    have marked : ¬outside r x.2 := by
      have yes := of_decide_eq_true active
      change t%p=r.val ∨ t%p=(r.val+1)%p at yes
      unfold outside
      rw [idx] at yes
      tauto
    have value := all x.2 marked x.1
    rw [on r x.2 x.1 a marked] at value
    change encode (double p r.val) (m*p) a (finProdFinEquiv (x.1,x.2))=
      (!double p r.val ((finProdFinEquiv (x.1,x.2)).val+1)) at value
    rw [eq] at value
    change simulate (double p r.val) (pad a) t 0=(!double p r.val (t+1)) at value
    rw [hit] at value
    cases double p r.val (t+1) <;> contradiction

abbrev Exceptional (m p : Nat) (r : Fin p) :=
  {a : Fin (m*p) → Bool // Clears p (m*p) (pad a) ∧ ¬Hits (double p r.val) (pad a) (m*p)}

private theorem character (m p : Nat) (hp : 3≤p) (r : Fin p) (room : r.val+1<m*p) (a : Row m p) :
    (Clears p (m*p) (pad a) ∧ ¬Hits (double p r.val) (pad a) (m*p)) ↔
      format r (coding m p r.val a) := by
  constructor
  · rintro ⟨clear,safe⟩
    refine ⟨(safe_iff m p r a).mp safe,?_⟩
    intro j
    rw [off_read r j a]
    exact (W51.IsolatedOccupancy.criterion m p (by omega) a).mp clear j.val
  · rintro ⟨marks,tails⟩
    have safe := (safe_iff m p r a).mpr marks
    have inside := rotated_white_pair p r.val (m*p) (pad a) hp r.isLt room safe
    refine ⟨(clears_iff p (m*p) (by omega) (pad a)).mpr ?_,safe⟩
    intro j
    by_cases ext : outside r j
    · let v : Other r := ⟨j,ext⟩
      have diff := tails v
      rw [off_read r v a] at diff
      have someWhite : ∃ i : Fin m, split (encode off (m*p) a) j i=false := by
        by_contra none
        apply diff
        funext i
        change split (encode off (m*p) a) j i=true
        cases e : split (encode off (m*p) a) j i with
        | true => rfl
        | false => exact False.elim (none ⟨i,e⟩)
      obtain ⟨i,white⟩ := someWhite
      let t := finProdFinEquiv (i,j)
      exact ⟨t.val,t.isLt,time_mod j i,white⟩
    · have which : j.val=r.val ∨ j.val=(r.val+1)%p := by unfold outside at ext; tauto
      rcases which with first | second
      · exact ⟨r.val,by omega,(Nat.mod_eq_of_lt r.isLt).trans first.symm,inside.1⟩
      · exact ⟨r.val+1,room,second.symm,inside.2⟩

private noncomputable def fill {m p : Nat} (r : Fin p) (data : Data m r) (j : Fin p) (i : Fin m) :=
  if h : outside r j then (data ⟨j,h⟩).val i else predicted r j i

private theorem shaped {m p : Nat} (r : Fin p) (data : Data m r) : format r (join (fill r data)) := by
  constructor
  · intro j marked i
    rw [split_join,fill,dif_neg marked]
  · intro j
    rw [split_join]
    have e : fill r data j.val=(data j).val := by funext i; rw [fill,dif_pos j.property]
    rw [e]
    exact (data j).property

private noncomputable def correspondence (m p : Nat) (hp : 3≤p) (r : Fin p) (room : r.val+1<m*p) :
    Exceptional m p r ≃ Data m r where
  toFun a j := ⟨split (coding m p r.val a.val) j.val,((character m p hp r room a.val).mp a.property).2 j⟩
  invFun data := ⟨(coding m p r.val).symm (join (fill r data)),by
    apply (character m p hp r room _).mpr
    rw [Equiv.apply_symm_apply]
    exact shaped r data⟩
  left_inv a := by
    apply Subtype.ext
    apply (coding m p r.val).injective
    rw [Equiv.apply_symm_apply]
    conv_rhs => rw [←join_split (coding m p r.val a.val)]
    apply congrArg join
    funext j i
    by_cases ext : outside r j
    · rw [fill,dif_pos ext]
    · rw [fill,dif_neg ext]
      exact (((character m p hp r room _).mp a.property).1 j ext i).symm
  right_inv data := by
    funext j
    apply Subtype.ext
    change split (coding m p r.val ((coding m p r.val).symm (join (fill r data)))) j.val=(data j).val
    rw [Equiv.apply_symm_apply,split_join]
    funext i
    rw [fill,dif_pos j.property]

private theorem other_count {p : Nat} (hp : 3≤p) (r : Fin p) : Fintype.card (Other r)=p-2 := by
  classical
  let s : Fin p := ⟨(r.val+1)%p,Nat.mod_lt _ (by omega)⟩
  have gap : r≠s := by
    intro eq
    exact neighbor_ne p r.val (by omega) r.isLt (congrArg Fin.val eq).symm
  let deleted : Finset (Fin p) := {r,s}
  have correspond (j : Fin p) : j∈deletedᶜ ↔ outside r j := by
    simp only [deleted,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or]
    change (j≠r ∧ j≠s) ↔ (j.val≠r.val ∧ j.val≠s.val)
    simp only [Fin.ext_iff]
  rw [Fintype.card_of_subtype deletedᶜ correspond,Finset.card_compl]
  simp [deleted,gap]

/-- Exactly this many finite rows defeat the chosen adjacent word while
witnessing every isolated word of the same period. The expression is
uniform in the cyclic position, including the cut between p−1 and zero. -/
theorem card_eq (m p : Nat) (hp : 3≤p) (r : Fin p) (room : r.val+1<m*p) :
    Nat.card (Exceptional m p r)=(2^m-1)^(p-2) := by
  classical
  have col : Fintype.card (Column m)=2^m-1 := by
    change Fintype.card {v : Fin m → Bool // ¬v=(fun _ => true)}=2^m-1
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [Nat.card_congr (correspondence m p hp r room),Nat.card_eq_fintype_card,
    Fintype.card_fun,col,other_count hp r]

theorem every_rotation (m p : Nat) (hm : 2≤m) (hp : 3≤p) (r : Fin p) :
    Nat.card (Exceptional m p r)=(2^m-1)^(p-2) := by
  have size := Nat.mul_le_mul_right p hm
  have pos := r.isLt
  exact card_eq m p hp r (by omega)

private theorem wrap_empty (p : Nat) (hp : 3≤p) (r : Fin p) (wrap : r.val+1=p) :
    IsEmpty (Exceptional 1 p r) := by
  constructor
  intro a
  obtain ⟨t,before,phase,white⟩ := (clears_iff p (1*p) (by omega) (pad a.val)).mp
    a.property.1 ⟨0,by omega⟩
  have near : t<p := by simpa only [Nat.one_mul] using before
  have t0 : t=0 := by simpa only [Nat.mod_eq_of_lt near] using phase
  subst t
  have on : double p r.val 0=true := by
    apply decide_eq_true
    apply Or.inr
    rw [wrap,Nat.mod_self,Nat.zero_mod]
  have offNext : double p r.val 1=false := by
    apply decide_eq_false
    rw [Nat.mod_eq_of_lt (show 1<p by omega),wrap,Nat.mod_self]
    omega
  apply a.property.2
  refine ⟨0,by simpa only [Nat.one_mul] using (show 0<p by omega),on,?_⟩
  rw [offNext]
  exact white

private theorem zero_empty (p : Nat) (hp : 3≤p) (r : Fin p) : IsEmpty (Exceptional 0 p r) := by
  constructor
  intro a
  obtain ⟨t,impossible,_⟩ := (clears_iff p (0*p) (by omega) (pad a.val)).mp a.property.1 ⟨0,by omega⟩
  simpa only [Nat.zero_mul,Nat.not_lt_zero] using impossible

/-- At all horizons there is precisely one exceptional endpoint in the
formula: the last cyclic cut after only one complete period. -/
theorem all_horizons (m p : Nat) (hp : 3≤p) (r : Fin p) :
    Nat.card (Exceptional m p r)=
      if m=1 ∧ r.val+1=p then 0 else (2^m-1)^(p-2) := by
  by_cases stop : m=1 ∧ r.val+1=p
  · rcases stop with ⟨rfl,wrap⟩
    letI : IsEmpty (Exceptional 1 p r) := wrap_empty p hp r wrap
    simp [wrap]
  · rw [if_neg stop]
    by_cases none : m=0
    · subst m
      letI : IsEmpty (Exceptional 0 p r) := zero_empty p hp r
      simp [show p-2≠0 by omega]
    · by_cases one : m=1
      · subst m
        have hr := r.isLt
        exact card_eq 1 p hp r (by rw [Nat.one_mul]; omega)
      · exact every_rotation m p (by omega) hp r

#print axioms all_horizons
#print axioms card_eq
#print axioms every_rotation
end W51.OneAdjacentCount
