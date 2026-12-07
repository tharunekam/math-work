module
prelude
public import PositiveGapGeometry
public import Init.Data.List.Pairwise
public import Init.Data.List.Perm
public import Init.Omega
public import Init.ByCases

@[expose] public section
namespace Erdos41.GapPaletteCuts

def Gap (P : Nat → Prop) (d : Nat) : Prop :=
  ∃ a b, P a ∧ P b ∧ a < b ∧ b-a = d

/-- A gap colour class may contain no two gaps whose sum is any old gap. -/
def Proper {K : Type u} (P keep : Nat → Prop) (colour : Nat → K) : Prop :=
  ∀ x y, Gap P x → Gap P y → keep x → keep y → Gap P (x+y) → colour x ≠ colour y

/-- A retained arc enters the colour cut at its upper endpoint. -/
def Incoming {K : Type u} (P keep : Nat → Prop) (colour : Nat → K) (v : Nat) (k : K) : Prop :=
  ∃ u, P u ∧ u<v ∧ keep (v-u) ∧ colour (v-u)=k

theorem cut_certificate {K : Type u} {P keep : Nat → Prop} {colour : Nat → K}
    (proper : Proper P keep colour) {a b : Nat} (ha : P a) (hb : P b)
    (order : a<b) (useGap : keep (b-a)) :
    Incoming P keep colour b (colour (b-a)) ∧ ¬Incoming P keep colour a (colour (b-a)) := by
  refine ⟨⟨a,ha,order,useGap,rfl⟩,?_⟩
  rintro ⟨u,hu,ua,kept,same⟩
  exact proper (a-u) (b-a) ⟨u,a,hu,ha,ua,rfl⟩ ⟨a,b,ha,hb,order,rfl⟩ kept useGap
    ⟨u,b,hu,hb,by omega,by omega⟩ same

/-- For a true B3 row the existence of cuts is also sufficient, regardless
of how many labels have been erased or how far away the sum is realized. -/
theorem proper_iff_cuts {K : Type u} {P keep : Nat → Prop} (unique : ListTripleBridge.Unique P)
    (colour : Nat → K) : Proper P keep colour ↔
    ∃ masks : Nat → K → Prop, ∀ a b, P a → P b → a<b → keep (b-a) →
      masks b (colour (b-a)) ∧ ¬masks a (colour (b-a)) := by
  constructor
  · intro proper
    exact ⟨Incoming P keep colour,fun _ _ ha hb lt kept => cut_certificate proper ha hb lt kept⟩
  · rintro ⟨masks,uses⟩ x y ⟨a,b,ha,hb,ab,rfl⟩ ⟨c,d,hc,hd,cd,rfl⟩ kx ky
      ⟨e,f,he,hf,ef,sum⟩ same
    have hx := uses a b ha hb ab kx
    have hy := uses c d hc hd cd ky
    rcases PositiveGapGeometry.schur_chain unique ha hb hc hd he hf ab cd ef (by omega)
      with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact hy.2 (same ▸ hx.1)
    · exact hx.2 (same.symm ▸ hy.1)

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]; omega

private theorem word_mem (s : List Bool) : s ∈ words s.length := by
  induction s with
  | nil => simp [words]
  | cons b s ih =>
    cases b with
    | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨s,ih,rfl⟩)
    | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨s,ih,rfl⟩)

private theorem map_eq_at {K : Type u} {f g : K → Bool} (ks : List K) {k : K}
    (mem : k ∈ ks) (eq : ks.map f=ks.map g) : f k=g k := by
  induction ks with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons a rest ih =>
    change f a :: rest.map f = g a :: rest.map g at eq
    rcases List.mem_cons.mp mem with rfl | later
    · exact (List.cons.inj eq).1
    · exact ih later (List.cons.inj eq).2

/-- Every finite set of sites has a map into the binary palette words.
Every pair of different sites with the same word has an erased gap. -/
theorem erased_within_fibres {K : Type u} {P keep : Nat → Prop} {colour : Nat → K}
    (proper : Proper P keep colour) (ks : List K)
    (allowed : ∀ d, Gap P d → keep d → colour d ∈ ks) :
    ∃ code : Nat → List Bool, (∀ a, code a ∈ words ks.length) ∧
      ∀ a b, P a → P b → a<b → code a=code b → ¬keep (b-a) := by
  classical
  let bit := fun v (k : K) => decide (Incoming P keep colour v k)
  let code := fun v => ks.map (bit v)
  refine ⟨code,?_,?_⟩
  · intro a
    have h := word_mem (code a)
    simpa only [code,List.length_map] using h
  · intro a b ha hb ab eq kept
    let k := colour (b-a)
    have member : k ∈ ks := allowed _ ⟨a,b,ha,hb,ab,rfl⟩ kept
    have bits : bit a k=bit b k := map_eq_at ks member eq
    obtain ⟨yes,no⟩ := cut_certificate proper ha hb ab kept
    simp [bit,k,yes,no] at bits

/-- A retained complete set of sites has size at most two to the number
of available colours. The global sum tests in Proper include all row sites. -/
theorem complete_bound {K : Type u} {P keep : Nat → Prop} {colour : Nat → K}
    (proper : Proper P keep colour) (ks : List K)
    (allowed : ∀ d, Gap P d → keep d → colour d ∈ ks)
    (sites : List Nat) (nd : sites.Nodup) (support : ∀ a ∈ sites, P a)
    (complete : ∀ a ∈ sites, ∀ b ∈ sites, a<b → keep (b-a)) :
    sites.length ≤ 2^ks.length := by
  obtain ⟨code,valid,erase⟩ := erased_within_fibres proper ks allowed
  have inj : ∀ a ∈ sites, ∀ b ∈ sites, code a=code b → a=b := by
    intro a ha b hb eq
    by_cases ab : a<b
    · exact False.elim (erase a b (support _ ha) (support _ hb) ab eq (complete _ ha _ hb ab))
    by_cases ba : b<a
    · exact False.elim (erase b a (support _ hb) (support _ ha) ba eq.symm (complete _ hb _ ha ba))
    omega
  have mapped : (sites.map code).Nodup := by
    apply List.pairwise_map.mpr
    exact nd.imp_of_mem (fun ha hb ne eq => ne (inj _ ha _ hb eq))
  have subset : sites.map code ⊆ words ks.length := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
    exact valid a
  simpa only [List.length_map,words_length] using mapped.length_le_of_subset subset

end Erdos41.GapPaletteCuts
