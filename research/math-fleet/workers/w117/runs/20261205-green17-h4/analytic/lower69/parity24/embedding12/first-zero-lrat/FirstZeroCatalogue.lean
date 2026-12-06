import FirstZeroMeaning
import Affine138
import Three62
import Catalogue26

/-! Exhaust the first positive red site and recover both exact twelve-point sets from the original interval bounds. -/
namespace Green17FirstZero
open Green17Prefix204 Green17Prefix138
open Green17Embed12.Catalogue

private theorem population_eq_count (g : Nat → Bool) (n : Nat) :
    population g n=count g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [population,count,ih,Nat.zero_add]

private theorem pop_add (g : Nat → Bool) (s w : Nat) :
    population g (s+w)=population g s+count g s w := by
  induction w with
  | zero => simp [count]
  | succ n ih =>
    change population g (s+n)+(if g (s+n) then 1 else 0) =
      population g s+(count g s n+(if g (s+n) then 1 else 0))
    rw [ih,Nat.add_assoc]

private theorem pop_mono (g : Nat → Bool) : Monotone (population g) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [population]
  omega

private theorem width_bound {g : Nat → Bool} (loc : Local g) (s w b : Nat)
    (member : (w,b)∈widths) (fit : s+w≤139) : b≤count g s w := by
  simp only [widths,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
  rcases member with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Green17Affine138.blocks g loc.hit s 1 fit
  · exact Green17Affine138.blocks g loc.hit s 2 fit
  · exact Green17Affine138.blocks g loc.hit s 3 fit
  · exact Green17Three62.interval g 139 s loc.free loc.hit fit
  · exact Green17Affine138.count_packet _ _ _ _ (Green17Affine138.five g loc.free loc.hit s fit)
  · exact Green17Affine138.count_packet _ _ _ _ (Green17Affine138.six g loc.free loc.hit s fit)
  · exact Green17Affine138.eight g loc.free loc.hit s fit

theorem windows_real {g : Nat → Bool} (loc : Local g) (cap : population g 139≤12)
    {c : Clause} (member : c∈intervals) : meets g c := by
  obtain ⟨⟨w,b⟩,rule,h⟩:=List.mem_flatMap.mp member
  obtain ⟨s,sm,h⟩:=List.mem_flatMap.mp h
  obtain ⟨k,km,rfl⟩:=List.mem_map.mp h
  have room := List.mem_range.mp sm
  have kp := List.mem_range.mp km
  have fit : s+w≤139 := by omega
  have low := width_bound loc s w b rule fit
  have add := pop_add g s w
  have high := pop_mono g fit
  have a := read_count g (i:=s) (k:=k) (by omega) (by omega)
  by_cases left : k≤population g s
  · have lim : k+b≤13 := by omega
    have z : k+b≤population g (s+w) := by omega
    have target := read_count g (i:=s+w) (k:=k+b) fit lim
    simp [meets,window,pos,neg,lim,target,z]
  · simp [meets,window,pos,neg,a,left]

theorem free_red {g : Nat → Bool} (loc : Local g) : Free g 2 true := by
  intro a d dp room all
  exact loc.free a d dp room (by simpa using all 0) (by simpa using all 1) (by simpa using all 2)

theorem free_blue {g : Nat → Bool} (loc : Local g) : Free g 16 false := by
  intro a d dp room all
  obtain ⟨j,hj,hit⟩:=loc.hit a d dp room
  exact Bool.noConfusion (hit.symm.trans (all ⟨j,hj⟩))

theorem block_real {g : Nat → Bool} {p : List Nat}
    (fit : ∀i∈p,i<139) (bad : ¬∀i∈p,g i=true) : meets g (block p) := by
  push Not at bad
  obtain ⟨i,mem,miss⟩:=bad
  have zero : g i=false := by cases e:g i <;> simp_all
  exact List.any_eq_true.mpr ⟨neg (.cell i),List.mem_map.mpr ⟨i,mem,rfl⟩,
    by simp [neg,read_cell g (fit i mem),zero]⟩

private theorem in16 : ∀i∈pattern16,i<139 := by
  intro i hi
  simp [pattern16] at hi
  omega

private theorem in17 : ∀i∈pattern17,i<139 := by
  intro i hi
  simp [pattern17] at hi
  omega

private theorem context_real {g : Nat → Bool} {second : Nat}
    (one : 1≤second) (bound : second≤17) (cap : population g 139≤12)
    (left : g 0=true) (last : g 138=false) (red : g second=true)
    (prior : ∀i,0< i → i<second → g i=false)
    (b16 : ¬∀i∈pattern16,g i=true) (b17 : ¬∀i∈pattern17,g i=true) :
    ∀c∈context second, meets g c := by
  intro c h
  rcases List.mem_append.mp h with earlier|hb
  · rcases List.mem_append.mp earlier with before|hr
    · rcases List.mem_append.mp before with hs|hp
      · have hi : ¬13≤population g 139 := by omega
        have bot : read g (address .bot)=false := rfl
        have top : read g (address .top)=true := rfl
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl <;>
          simp [meets,pos,neg,top,bot,read_cell,read_count,hi,left,last]
      · obtain ⟨i,hm,rfl⟩:=List.mem_map.mp hp
        have hlt:=List.mem_range.mp hm
        simp [meets,neg,read_cell g (show i+1<139 by omega),prior (i+1) (by omega) (by omega)]
    · have eqn := List.mem_singleton.mp hr
      subst c
      simp [meets,pos,read_cell g (show second<139 by omega),red]
  · split at hb
    · simp only [List.mem_singleton] at hb
      subst c
      exact block_real in16 b16
    · split at hb
      · simp only [List.mem_singleton] at hb
        subst c
        exact block_real in17 b17
      · exact False.elim (List.not_mem_nil hb)

theorem catalogue_red_sets (numeric : ∀j : Nat,1≤j → j≤17 → (source j true).Unsat)
    (g : Nat → Bool) (loc : Local g) (cap : population g 139≤12)
    (left : g 0=true) (last : g 138=false) :
    (∀i∈pattern16,g i=true) ∨ (∀i∈pattern17,g i=true) := by
  classical
  by_contra neither
  have b16 : ¬∀i∈pattern16,g i=true := fun h => neither (Or.inl h)
  have b17 : ¬∀i∈pattern17,g i=true := fun h => neither (Or.inr h)
  obtain ⟨j,jb,hj⟩:=loc.hit 1 1 (by decide) (by decide)
  have ex : ∃s : Nat,1≤s ∧ s≤17 ∧ g s=true := ⟨1+j,by omega,by omega,by simpa using hj⟩
  let second := Nat.find ex
  obtain ⟨one,bound,red⟩:=Nat.find_spec ex
  have prior : ∀i,0< i → i<second → g i=false := by
    intro i ip ib
    cases e:g i with
    | false => rfl
    | true =>
      have le : second ≤ i := Nat.find_min' ex (m:=i) ⟨by omega,by omega,e⟩
      omega
  have good := realize g second true (by
    intro c hc
    simp [symbolic,or_assoc] at hc
    rcases hc with hr|hb|hs|hw|he
    · exact geometry_meets (by simpa using free_red loc) hr
    · exact geometry_meets (by simpa using free_blue loc) hb
    · exact all_transitions g hs
    · exact windows_real loc cap hw
    · exact context_real one bound cap left last red prior b16 b17 c he)
  exact Bool.noConfusion (((numeric second one bound) _).symm.trans good)

theorem identify {g : Nat → Bool} {p : List Nat} (cap : population g 139≤12)
    (size : p.length=12) (distinct : p.Nodup) (fit : ∀i∈p,i<139)
    (red : ∀i∈p,g i=true) : Identifies g p := by
  intro i bound
  by_cases mem : i∈p
  · simpa [mem] using red i mem
  · have absent : g i=false := by
      cases e:g i with
      | false => rfl
      | true =>
        have nd:(i::p).Nodup:=List.nodup_cons.mpr ⟨mem,distinct⟩
        have limit:=count_of_original_points g 0 139 (i::p) nd (by
          intro j hj
          rcases List.mem_cons.mp hj with rfl|inside
          · exact ⟨Nat.zero_le _,bound,e⟩
          · exact ⟨Nat.zero_le _,fit j inside,red j inside⟩)
        simp only [List.length_cons,size] at limit
        rw [population_eq_count] at cap
        omega
    simpa [mem] using absent

theorem first_site_catalogue (numeric : ∀j : Nat,1≤j → j≤17 → (source j true).Unsat)
    (g : Nat → Bool) (loc : Local g) (cap : population g 139≤12)
    (left : g 0=true) (last : g 138=false) :
    Identifies g pattern16 ∨ Identifies g pattern17 := by
  rcases catalogue_red_sets numeric g loc cap left last with a|b
  · exact Or.inl (identify cap rfl (by decide) in16 a)
  · exact Or.inr (identify cap rfl (by decide) in17 b)

#print axioms first_site_catalogue
end Green17FirstZero
