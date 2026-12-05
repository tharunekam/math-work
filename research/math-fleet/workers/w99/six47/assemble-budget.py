from pathlib import Path
here=Path(__file__).resolve().parent
base='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2';leaf='.R1.H3.R3.H1.R1.H1.R1.H3.R2.H2'
target=base+leaf;red=target.rsplit('.',1)[0];ns='R_'+red.replace('.','_')
source=(here/'proofs/t.R1.H3.R3.H1.R1.H1.R1.H4.lean').read_text()
source=source[:source.index('def k0_0 : Key')].split('\n',1)[1]
end="""
-- The squarefree residual supply for the least-prime 47 case is 3·11·13·31·37·47.
def w99key : Key := ⟨48,26,[3,11,13,31,37,47]⟩
set_option maxRecDepth 131072 in
noncomputable def w99parts : Market.Rebate.Parts := eval% proposeParts w99key []
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem w99pass : Market.Rebate.Checked pool (cache []) w99parts := verifyParts _ _
theorem w99dead : Dead 48 26 [3,11,13,31,37,47] := stitch w99key [] w99parts nilClosed w99pass
end BudgetWalk.Literal

theorem OMA.solution : OMA.NAMESPACE.H2 := by
  intro Q qual ledger below near
  apply BudgetWalk.Literal.w99dead Q
  have supply : ([3,11,13,31,37,47] : List ℕ).prod = 23126961 := by decide
  refine ⟨fun q h => ⟨(qual q h).1, by have := (qual q h).2.1; omega⟩,
    ?_, by decide, ?_, ?_, fun q h => (qual q h).2.1, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp hQ
    have hlarge := (qual p hQ).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  · intro p hp hQ
    have hlarge := (qual p hQ).2.1
    have hnot137 := (qual p hQ).2.2.1
    have hnot547 := (qual p hQ).2.2.2
    simp only [BudgetWalk.fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · simpa only [supply] using ledger
  · simpa only [supply] using below
  · simpa only [supply] using near
""".replace('NAMESPACE',ns)
out=here/'candidate47';(out/'proofs').mkdir(parents=True,exist_ok=True);(out/'reductions').mkdir(exist_ok=True)
(out/'proofs'/(target+'.lean')).write_text('import OMAReductions.'+ns+'\n'+source+end)
(out/'reductions'/(red+'.lean')).write_bytes((here/'reductions'/('t'+leaf.rsplit('.',1)[0]+'.lean')).read_bytes())
