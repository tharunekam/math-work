import Mathlib

namespace OMA.OriginalChartCover
open Finset
open scoped BigOperators
open Classical

/-- A family of actual certificates hits every occurrence in the original
domain at least B times. Greedy choices then cover it up to an arbitrary
prescribed count, with a uniform bound on the number of certificates. -/
theorem sized_bounded_true_cover {X A:Type*} [Fintype A] [Nonempty A]
    (S:Finset X) (hit:X→A→Prop) {B T u:ℕ} (up:0<u)
    (sized:Fintype.card A*u≤B*T)
    (degree:∀ x∈S,B≤(univ.filter (fun a:A=>hit x a)).card) :
    ∃ (L:List A) (R:Finset X),R⊆S ∧ R.card<T ∧ L.length*u≤S.card ∧
      (∀ a∈L,u≤(S.filter (fun x=>hit x a)).card) ∧
      ∀ x∈S,x∈R ∨ ∃ a∈L,hit x a := by
  classical
  let hits (U:Finset X) (a:A):=U.filter (fun x=>hit x a)
  have pick (U:Finset X) (subset:U⊆S) (large:T≤U.card) : ∃ a,u≤(hits U a).card := by
    obtain ⟨a,_,largest⟩:=exists_max_image (univ:Finset A) (fun a=>(hits U a).card) univ_nonempty
    have incidence : (∑a,(hits U a).card)=∑ x∈U,(univ.filter (fun a:A=>hit x a)).card := by
      calc
        _ = ∑ a:A,∑ x∈U,if hit x a then (1:ℕ) else 0 := by simp [hits,sum_boole]
        _ = ∑ x∈U,∑ a:A,if hit x a then (1:ℕ) else 0 := sum_comm
        _ = _ := by simp [sum_boole]
    have low : B*U.card≤∑x∈U,(univ.filter (fun a:A=>hit x a)).card := by
      calc
        _ = ∑ _x∈U,B := by simp [mul_comm]
        _ ≤ _ := sum_le_sum (fun x hx=>degree x (subset hx))
    have high : (∑a,(hits U a).card)≤Fintype.card A*(hits U a).card := by
      calc
        _ ≤ ∑ _b:A,(hits U a).card:=sum_le_sum (fun b hb=>largest b hb)
        _ = _ := by simp
    rw [←incidence] at low
    have bound:=sized.trans ((Nat.mul_le_mul_left B large).trans (low.trans high))
    exact ⟨a,Nat.le_of_mul_le_mul_left bound Fintype.card_pos⟩
  have loop (k:ℕ) : ∀ U:Finset X,U⊆S→U.card=k→
      ∃ (L:List A) (R:Finset X),R⊆U ∧ R.card<T ∧ L.length*u≤U.card ∧
      (∀ a∈L,u≤(U.filter (fun x=>hit x a)).card) ∧
      ∀ x∈U,x∈R ∨ ∃ a∈L,hit x a := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U subset count
      by_cases small:U.card<T
      · exact ⟨[],U,Subset.rfl,small,by simp,by simp,fun x hx=>Or.inl hx⟩
      obtain ⟨a,enough⟩:=pick U subset (le_of_not_gt small)
      let C:=hits U a
      have cu:C⊆U:=filter_subset _ _
      have split: (U\C).card+C.card=U.card:=card_sdiff_add_card_eq_card cu
      have lt:(U\C).card<k:=by change u≤C.card at enough;omega
      obtain ⟨L,R,rem,smallR,len,floors,all⟩:=ih (U\C).card lt (U\C) (sdiff_subset.trans subset) rfl
      refine ⟨a::L,R,rem.trans sdiff_subset,smallR,?_,?_,?_⟩
      · rw [List.length_cons,Nat.succ_mul]
        change u≤C.card at enough
        omega
      · intro b hb
        rcases List.mem_cons.mp hb with eq|old
        · simpa only [eq] using enough
        · exact (floors b old).trans (card_le_card (by
            intro x hx
            exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩))
      · intro x hx
        by_cases chosen:x∈C
        · exact Or.inr ⟨a,List.mem_cons_self,(mem_filter.mp chosen).2⟩
        · rcases all x (mem_sdiff.mpr ⟨hx,chosen⟩) with hr|⟨b,hb,ok⟩
          · exact Or.inl hr
          · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,ok⟩
  exact loop S.card S Subset.rfl rfl

/-- A family of actual certificates hits every occurrence in the original
domain at least B times. Greedy choices then cover it up to an arbitrary
prescribed count, with a uniform bound on the number of certificates. -/
theorem bounded_true_cover {X A:Type*} [Fintype A] [Nonempty A]
    (S:Finset X) (hit:X→A→Prop) {B T u:ℕ} (up:0<u)
    (sized:Fintype.card A*u≤B*T)
    (degree:∀ x∈S,B≤(univ.filter (fun a:A=>hit x a)).card) :
    ∃ (L:List A) (R:Finset X),R⊆S ∧ R.card<T ∧ L.length*u≤S.card ∧
      ∀ x∈S,x∈R ∨ ∃ a∈L,hit x a := by

  obtain ⟨L,R,sub,small,count,_,cover⟩ := sized_bounded_true_cover S hit up sized degree
  exact ⟨L,R,sub,small,count,cover⟩

end OMA.OriginalChartCover
