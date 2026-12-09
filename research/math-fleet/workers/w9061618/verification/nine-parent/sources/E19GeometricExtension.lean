import E19FreshMask
import E19Unordered
import Init.Data.List.Nat.Range

namespace E19GeometricExtension
open E19MaskKey E19Select E19Unordered

def old (rows : List Nat) (i x : Nat) := entry rows i x = true

private theorem outside {rows : List Nat} {w : Nat} (bounded : ∀ m ∈ rows, m < 2^w)
    {x : Nat} (above : w ≤ x) (i : Nat) : ¬old rows i x := by
  cases eq : rows[i]? with
  | none => simp [old,entry,eq]
  | some m =>
    have small := Nat.lt_of_lt_of_le (bounded m (List.mem_of_getElem? eq))
      (Nat.pow_le_pow_right Nat.zero_lt_two above)
    simp [old,entry,eq,Nat.testBit_lt_two_pow small]

/-- A geometric extension with the listed old-incidence representatives occurs
in the numeric enumeration up to a bijection that fixes the distinguished hole.
The same bijection preserves each old block individually. -/
theorem capture (rows : List Nat) (newMask width size minimum cost : Nat)
    (available chosen : List Site) (fresh : List Nat)
    (rep : (Nat → Prop) → Nat)
    (repType : ∀ x, E19Incidence.signature (old rows)
      (rep (E19Incidence.signature (old rows) x)) = E19Incidence.signature (old rows) x)
    (linear : ∀ i x y, newMask.testBit x = true → newMask.testBit y = true →
      old rows i x → old rows i y → x = y)
    (chosenOK : chosen ∈ select 0 available)
    (representatives : ∀ y, y ∈ chosen.map Prod.snd ↔
      ∃ x, newMask.testBit x = true ∧ (∃ i, old rows i x) ∧
        rep (E19Incidence.signature (old rows) x) = y)
    (freshND : fresh.Nodup)
    (freshSpec : ∀ x, x ∈ fresh ↔ newMask.testBit x = true ∧ ∀ i, ¬old rows i x)
    (sizeCount : size = chosen.length + fresh.length)
    (smallLines : ∀ m ∈ rows, m < 2^width) (newBound : newMask < 2^12)
    (minimumSize : minimum ≤ size) (sizeLimit : size < 6)
    (fits : width + fresh.length ≤ 12)
    (budget : cost + (size * (size - 1) / 2 - 1) ≤ 23) :
    ∃ m ∈ extensions available width minimum cost,
      Equivalent 12 (newMask :: rows) (m :: rows) := by
  let target := List.range' width fresh.length
  have targetSpec (y : Nat) : y ∈ target ↔ width ≤ y ∧ y < width + fresh.length :=
    List.mem_range'_1
  have equalLength : fresh.length = target.length := by simp [target]
  obtain ⟨f,g,gf,fg,preserve,transport,fix⟩ := E19Incidence.normalize_extension
    (old rows) (fun x => newMask.testBit x = true) rep repType linear fresh target
    freshND (List.nodup_range' 1) equalLength freshSpec
    (fun x hx i => outside smallLines ((targetSpec x).mp hx).1 i)
  have freshCount : size - chosen.length = fresh.length := by omega
  obtain ⟨sub,dis⟩ := (select_spec available chosen 0).mp chosenOK
  have candidate := (extensions_spec available width minimum cost (withFresh width size chosen)).mpr
    ⟨chosen,sub,dis,size,sizeLimit,minimumSize,by omega,by omega,budget,rfl⟩
  have outsideFix (x : Nat) (high : 12 ≤ x) : f x = x := by
    have absent := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le newBound
      (Nat.pow_le_pow_right Nat.zero_lt_two high))
    apply fix x (fun i => outside smallLines (by omega) i)
    · exact fun hx => Bool.noConfusion (absent.symm.trans ((freshSpec x).mp hx).1)
    · intro hx
      have hy := ((targetSpec x).mp hx).2
      omega
  have newMatch : sameIncidence f newMask (withFresh width size chosen) := by
    intro x
    apply Bool.eq_iff_iff.mpr
    have geometric : newMask.testBit x = true ↔ ∃ z, newMask.testBit z = true ∧ f z = f x := by
      constructor
      · intro hx; exact ⟨x,hx,rfl⟩
      · rintro ⟨z,hz,eq⟩
        have zx : z = x := (gf z).symm.trans ((congrArg g eq).trans (gf x))
        exact zx ▸ hz
    rw [E19FreshMask.withFresh_spec,freshCount]
    exact geometric.trans ((transport (f x)).trans
      (or_congr (representatives (f x)).symm (targetSpec (f x))))
  have oldMatch (m : Nat) (hm : m ∈ rows) : sameIncidence f m m := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hm
    intro x
    have invariant := (preserve i x).symm
    simpa only [old,entry,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
      using Bool.eq_iff_iff.mpr invariant
  refine ⟨_,candidate,f,g,gf,fg,outsideFix,?_,?_⟩
  · intro m hm
    rcases List.mem_cons.mp hm with h | h
    · subst m; exact ⟨_,List.mem_cons_self,newMatch⟩
    · exact ⟨m,List.mem_cons_of_mem _ h,oldMatch m h⟩
  · intro n hn
    rcases List.mem_cons.mp hn with h | h
    · subst n; exact ⟨_,List.mem_cons_self,newMatch⟩
    · exact ⟨n,List.mem_cons_of_mem _ h,oldMatch n h⟩

end E19GeometricExtension
#print axioms E19GeometricExtension.capture
