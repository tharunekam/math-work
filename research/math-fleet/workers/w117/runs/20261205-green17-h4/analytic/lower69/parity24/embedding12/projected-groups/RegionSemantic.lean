import FirstZeroCatalogue

/-! Predicate carried by a source branch of the exact twelve-red catalogue. -/
namespace Green17FirstZero.Region
open Green17Embed12.Catalogue

def prefixCells (known : List Nat) : List Clause :=
  (List.range ((known.getLast?.getD 0)+1)).map fun i => [(.cell i,decide (i∈known))]

def context (known : List Nat) (patterns : List (List Nat)) : List Clause :=
  [[pos .top],[neg .bot],[neg (.count 139 13)],[neg (.cell 138)],[pos (.count 139 12)]] ++
    prefixCells known ++ patterns.map block
def physical (known : List Nat) (patterns : List (List Nat)) : List Clause :=
  geometry 2 false ++ geometry 16 true ++ transitions ++ intervals ++ context known patterns
def source (known : List Nat) (patterns : List (List Nat)) : Std.Sat.CNF Nat :=
  ⟨(((physical known patterns).map encode).filter keep).toArray⟩

def Prefix (g : Nat → Bool) (known : List Nat) : Prop :=
  ∀i : Nat,i≤known.getLast?.getD 0 → g i=decide (i∈known)

def CatalogueShape (p : List Nat) := p.length=12 ∧ p.Nodup ∧ ∀i∈p,i<139

theorem classification (known : List Nat) (patterns : List (List Nat))
    (closed : (source known patterns).Unsat) (fit : known.getLast?.getD 0<139)
    (wellformed : ∀p∈patterns,CatalogueShape p)
    (g : Nat → Bool) (loc : Local g) (exactCount : Green17FirstZero.population g 139=12)
    (last : g 138=false) (front : Prefix g known) :
    ∃p∈patterns,Identifies g p := by
  classical
  by_contra no
  have red_block {p : List Nat} (inside : p∈patterns) : ¬∀i∈p,g i=true := by
    intro allRed
    obtain ⟨len,nd,bound⟩:=wellformed p inside
    exact no ⟨p,inside,identify (by omega) len nd bound allRed⟩
  have ctx : ∀c∈context known patterns,meets g c := by
    intro c hc
    simp only [context,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with fixed|pref|blocks
    · have bot : read g (address .bot)=false := rfl
      have top : read g (address .top)=true := rfl
      rcases fixed with rfl|rfl|rfl|rfl|rfl <;>
        simp [meets,pos,neg,bot,top,read_cell,read_count,exactCount,last]
    · obtain ⟨j,mem,rfl⟩:=List.mem_map.mp pref
      have lim:=List.mem_range.mp mem
      have valid:=front j (by omega)
      simp [meets,read_cell g (show j<139 by omega),valid]
    · obtain ⟨p,inside,rfl⟩:=List.mem_map.mp blocks
      exact block_real (wellformed p inside).2.2 (red_block inside)
  have all : ∀c∈physical known patterns,meets g c := by
    intro c hc
    simp [physical] at hc
    rcases hc with red|blue|steps|windows|rest
    · exact geometry_meets (by simpa using free_red loc) red
    · exact geometry_meets (by simpa using free_blue loc) blue
    · exact all_transitions g steps
    · exact windows_real loc (by omega) windows
    · exact ctx c rest
  have ok : (source known patterns).eval (read g)=true := by
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro c hc
    change c∈(((physical known patterns).map encode).filter keep).toArray at hc
    have h : c∈((physical known patterns).map encode).filter keep := by simpa using hc
    obtain ⟨row,mem,rfl⟩:=List.mem_map.mp (List.mem_filter.mp h).1
    simpa [encode,meets,List.any_map,Function.comp_def] using all row mem
  exact Bool.noConfusion ((closed _).symm.trans ok)

#print axioms classification
end Green17FirstZero.Region
