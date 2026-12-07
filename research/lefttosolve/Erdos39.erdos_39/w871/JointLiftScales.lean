prelude
import JointLiftRanks
import Init.Data.Fin.Lemmas

namespace Erdos39.JointLiftScales
open Arc123Arithmetic TerminalChain TwoLiftGap JointLiftRanks

private theorem findStep {i pool bs last} (walk : Chain i pool bs last) :
    ∀ t, i≤t → t<25 → ∃ b∈bs, ∃ v w, Step t v b w := by
  induction walk with
  | stop => intro t lo hi; omega
  | @next i pool b tail bs last h _ ih =>
    intro t lo hi
    by_cases eq : t=i
    · subst t; exact ⟨b,List.mem_cons_self,pool,tail,h⟩
    · obtain ⟨d,hd,v,w,hs⟩ := ih t (by omega) hi
      exact ⟨d,List.mem_cons_of_mem _ hd,v,w,hs⟩

private def Good {bs} (i : Fin 52) (k : Key bs) :=
  (ranks k).Nodup ∧ (ranks k).length=quota (72+i.val) ∧
    ∀ x∈ranks k, ∀ y∈ranks k, x<y →
     (old:Int)<mark c p (origin k) y-mark c p (origin k) x ∧
      mark c p (origin k) y-mark c p (origin k) x < ((2^(72+i.val):Nat):Int)

private theorem key_exists {bs last} (walk : Chain 0 InitialLiftInventory.pool bs last) (i : Fin 52) :
    ∃ k : Key bs, Good i k := by
  by_cases hi : i.val<27
  · obtain ⟨nd,sz⟩ := InitialLiftInventory.rank_count i.val hi
    exact ⟨.inl ⟨i.val,hi⟩, nd,sz,fun _ hx _ hy hxy => InitialLiftInventory.gap_bounds hi hx hy hxy⟩
  · have htail : 51-i.val<25 := by omega
    have id : 123-(51-i.val)=72+i.val := by omega
    obtain ⟨b,hb,u,v,st⟩ := findStep walk (51-i.val) (Nat.zero_le _) htail
    have hsize := st.2.2.1
    rw [id] at hsize
    refine ⟨.inr ⟨b,hb⟩,st.2.1,hsize,?_⟩
    intro x hx y hy hxy
    have hgeom := pair_geometry htail st hx hy hxy
    rw [id] at hgeom
    exact hgeom

private theorem quota_increases (a b : Nat) (hab : a<b) (hb : b<52) :
    quota (72+a)<quota (72+b) := by
  have adj : ∀ i : Fin 51, quota (72+i.val)<quota (72+(i.val+1)) := by decide
  induction b with
  | zero => omega
  | succ b ih =>
    have hs := adj ⟨b,by omega⟩
    by_cases eq : a=b
    · subst a; exact hs
    · exact Nat.lt_trans (ih (by omega) (by omega)) hs

private theorem quota_inj (a b : Fin 52) (h : quota (72+a.val)=quota (72+b.val)) : a=b := by
  apply Fin.ext
  by_cases h₁ : a.val<b.val
  · exact False.elim ((Nat.ne_of_lt (quota_increases _ _ h₁ b.isLt)) h)
  · by_cases h₂ : b.val<a.val
    · exact False.elim ((Nat.ne_of_lt (quota_increases _ _ h₂ a.isLt)) h.symm)
    · omega

/-- All 52 lifted scales have actual jointly selected rank lists of the
prescribed quotas; one positive difference determines its scale and ranks. -/
theorem family : ∃ R : Fin 52 → List Nat, ∃ U : Fin 52 → Nat,
    (∀ i, (R i).Nodup ∧ (R i).length=quota (72+i.val)) ∧
    (∀ i, ∀ x∈R i, ∀ y∈R i, x<y →
      (old:Int)<mark c p (U i) y-mark c p (U i) x ∧
      mark c p (U i) y-mark c p (U i) x < ((2^(72+i.val):Nat):Int)) ∧
    (∀ i j, ∀ a∈R i, ∀ b∈R i, ∀ x∈R j, ∀ y∈R j, a<b →
      mark c p (U i) b-mark c p (U i) a=mark c p (U j) y-mark c p (U j) x →
      i=j ∧ a=x ∧ b=y) := by
  obtain ⟨bs,last,walk,_⟩ := InitialLiftInventory.terminal
  let key (i : Fin 52) := Classical.choose (key_exists walk i)
  have good (i : Fin 52) : Good i (key i) := Classical.choose_spec (key_exists walk i)
  refine ⟨fun i => ranks (key i),fun i => origin (key i),?_,?_,?_⟩
  · intro i
    exact ⟨(good i).1,(good i).2.1⟩
  · intro i
    exact (good i).2.2
  · intro i j a ha b hb x hx y hy hab he
    obtain ⟨hk,ha',hb'⟩ := pair_unique walk ha hb hx hy hab he
    have q : quota (72+i.val)=quota (72+j.val) := by
      rw [← (good i).2.1,← (good j).2.1,hk]
    exact ⟨quota_inj i j q,ha',hb'⟩

end Erdos39.JointLiftScales
