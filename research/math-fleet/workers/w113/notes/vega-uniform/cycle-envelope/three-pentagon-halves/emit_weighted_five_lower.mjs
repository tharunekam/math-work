import {readFileSync,writeFileSync} from "node:fs";
function generateSources(rows) {
 const output={};
 output['WeightedFiveDefs.lean'] = [
 'import BoxPolicy',
 'import BalancedFiveCollapse',
 'import Mathlib.Algebra.BigOperators.Fin',
 'import Mathlib.Tactic.FinCases',
 'import Mathlib.Tactic.Positivity',
 'import Mathlib.Tactic.NormNum',
 '',
 'open scoped BigOperators',
 'namespace VegaWeightedFive',
 'noncomputable section',
 '',
 'abbrev Point := Fin 5 → ℝ',
 'def hop (i : Fin 5) (n : ℕ) : Fin 5 := ⟨(i.val+n)%5, Nat.mod_lt _ (by decide)⟩',
 'def capacity (d : Point) (i : Fin 5) : ℝ := d (hop i 1) + d (hop i 2)',
 'def total (d : Point) : ℝ := d 0 + d 1 + d 2 + d 3 + d 4',
 'def energy (x : Point) : ℝ := x 0*x 1 + x 1*x 2 + x 2*x 3 + x 3*x 4 + x 4*x 0',
 'def BelowCandidates (d : Point) (K : ℝ) : Prop :=',
 '  ∀ i, K ≤ d i * capacity d i ∧ K ≤ d i * capacity d (hop i 2)',
 '',
 'theorem energy_eq (x : Point) : VegaTransport.form VegaBalancedCollapse.cycleAdj x x / 2 = energy x :=',
 '  VegaBalancedCollapse.cycle_energy x',
 '',
 'end',
 'end VegaWeightedFive',
 ''].join('\n');
 const lit=F=>F.length?'({'+F.join(', ')+'} : Finset (Fin 5))':'(∅ : Finset (Fin 5))';
 for(let p=0;p<5;p++){
   const table=rows.filter(t=>t.p===p);
   const s=['import WeightedFiveDefs','','open scoped BigOperators','namespace VegaWeightedFive','noncomputable section','set_option maxRecDepth 16000','','private theorem canonicalIndex0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = (0 : Fin 5) := rfl',
     'private theorem canonicalIndex1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = (1 : Fin 5) := rfl',
     'private theorem canonicalIndex2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = (2 : Fin 5) := rfl',
     'private theorem canonicalIndex3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = (3 : Fin 5) := rfl',
     'private theorem canonicalIndex4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = (4 : Fin 5) := rfl',
     '','-- Each row is a real polynomial identity or a strict linear infeasibility.',''];
   for(const t of table){
    const full=lit(t.full),pol='VegaBox.policy (capacity d) (total d) ('+p+' : Fin 5) '+full;
    const rem='total d - ∑ j ∈ '+full+', capacity d j';
    s.push('private theorem row'+p+'_'+t.m+' (d : Point) (positive : ∀ i, 0 < d i)',
     '    (K : ℝ) (below : BelowCandidates d K)',
     '    (lo : 0 ≤ '+rem+')',
     '    (hi : '+rem+' ≤ capacity d '+p+') :',
     '    K ≤ energy ('+pol+') := by');
    for(let i=0;i<5;i++)s.push('  have h'+i+' := positive '+i);
    if(t.kind==='infeasible'){
      s.push('  exfalso',
       '  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>',
       '    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>',
       '    linarith only [lo, hi, h0, h1, h2, h3, h4]','');
      continue;
    }
    const product='d '+t.i+' * capacity d '+t.j;
    const terms=t.terms.map(([i,j,k])=>(k===1?'':k+' * ')+'d '+i+' * d '+j).join(' + ');
    s.push('  have bound : K ≤ '+product+' := (below '+t.i+').'+(t.i===t.j?'1':'2'));
    s.push('  have identity : energy ('+pol+') =',
      '      '+product+(terms?' + ('+terms+')':'')+' := by',
      '    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>',
      '      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring',
      '  rw [identity]');
    if(terms)s.push('  have nn : 0 ≤ '+terms+' := by positivity','  exact bound.trans (le_add_of_nonneg_right nn)','');
    else s.push('  exact bound','');
   }
   s.push('private theorem masks'+p+' : ∀ F : Finset (Fin 5), ('+p+' : Fin 5) ∉ F →',
      '    '+table.map(t=>'F = '+lit(t.full)).join(' ∨\n    ')+' := by decide +kernel','');
   s.push('theorem pivot'+p+'_lower (d : Point) (positive : ∀ i, 0 < d i) (K : ℝ) (below : BelowCandidates d K)',
       '    (F : Finset (Fin 5)) (missing : ('+p+' : Fin 5) ∉ F)',
       '    (lo : 0 ≤ total d - ∑ j ∈ F, capacity d j)',
       '    (hi : total d - ∑ j ∈ F, capacity d j ≤ capacity d '+p+') :',
       '    K ≤ energy (VegaBox.policy (capacity d) (total d) ('+p+' : Fin 5) F) := by',
       '  rcases masks'+p+' F missing with '+table.map(()=>'rfl').join(' | '));
   for(const t of table)s.push('  · exact row'+p+'_'+t.m+' d positive K below lo hi');
   s.push('','end','end VegaWeightedFive','#print axioms VegaWeightedFive.pivot'+p+'_lower','');
   output['WeightedFivePivot'+p+'.lean']=s.join('\n');
 }
 output['WeightedFiveLower.lean']=[
   ...[0,1,2,3,4].map(p=>'import WeightedFivePivot'+p),'',
   'open scoped BigOperators','namespace VegaWeightedFive','noncomputable section','',
   'private def graph : SimpleGraph (Fin 5) where',
   '  Adj := VegaBalancedCollapse.cycleAdj',
   '  symm := by intro i j h; exact h.symm',
   '  loopless := by intro i; fin_cases i <;> decide',
   '',
   'private instance : DecidableRel graph.Adj := VegaBalancedCollapse.instDecidableRelCycleAdj',
   '',
   'theorem policy_lower (d : Point) (positive : ∀ i, 0 < d i) (K : ℝ) (below : BelowCandidates d K)',
   '    (p : Fin 5) (F : Finset (Fin 5)) (missing : p ∉ F)',
   '    (lo : 0 ≤ total d - ∑ j ∈ F, capacity d j)',
   '    (hi : total d - ∑ j ∈ F, capacity d j ≤ capacity d p) :',
   '    K ≤ energy (VegaBox.policy (capacity d) (total d) p F) := by',
   '  fin_cases p',
   ...[0,1,2,3,4].map(p=>'  · exact pivot'+p+'_lower d positive K below F missing lo hi'),'',
   'private theorem graph_energy (x : Point) : VegaBox.orderedEnergy graph x = 2 * energy x := by',
   '  have e := energy_eq x',
   '  change VegaBox.orderedEnergy graph x / 2 = energy x at e',
   '  linarith only [e]','',
   '/-- Every arbitrary real selector in the light chamber is bounded below by',
   'each common lower bound on the ten explicit candidate energies. -/',
   'theorem all_real_halves_lower (d : Point) (positive : ∀ i, 0 < d i)',
   '    (K : ℝ) (below : BelowCandidates d K) (x : Point)',
   '    (fit : ∀ i, 0 ≤ x i ∧ x i ≤ capacity d i) (mass : (∑ i, x i) = total d) :',
   '    K ≤ energy x := by',
   '  obtain ⟨p,F,missing,_,lo,hi,_,_,compare⟩ :=',
   '    VegaBox.exists_policy_no_larger graph (capacity d) x (total d) fit mass',
   '  have e := policy_lower d positive K below p F missing lo hi',
   '  rw [graph_energy, graph_energy] at compare',
   '  linarith only [e, compare]','',
   'end','end VegaWeightedFive','#print axioms VegaWeightedFive.all_real_halves_lower',''
 ].join('\n').replace('by intro i j h; exact h.symm','⟨by intro i j h; exact h.elim Or.inr Or.inl⟩').replace('by intro i; fin_cases i <;> decide','⟨by intro i; fin_cases i <;> decide⟩').replace(':= VegaBalancedCollapse.instDecidableRelCycleAdj',':= by change DecidableRel VegaBalancedCollapse.cycleAdj; infer_instance');
 return output;
}
const records=JSON.parse(readFileSync(process.argv[2],'utf8'));
for(const [name,source] of Object.entries(generateSources(records)))writeFileSync(process.argv[3]+'/'+name,source);
