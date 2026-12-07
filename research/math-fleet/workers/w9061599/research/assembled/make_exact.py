from pathlib import Path
import json,re,sys
from assemble import read_certificate,tiered,shards,array
sys.path.insert(0,'cert')
from geometric_cnf import FIXED
d=Path('/workspaces/fleet-recovery-dec07');w=Path.cwd()
x=json.loads((d/'fresh-prize-audit/prize107-exact/live.json').read_text());base=next((d/'w241-clean/review/proofs').glob('*H4.lean')).read_text()
ids,rows,hints=read_certificate(w/'exact.lrat');n=len(rows)-len(hints);last=len(rows)-1
prefix=base[:base.index('def lit0 :')]
prefix=x['skeleton'].splitlines()[0]+'\n'+prefix[prefix.index('import Mathlib'):]
prefix=re.sub(r'/-!.*?-/',"""/-!
A packet-coloring case of Erdős 107 on 16 ordered points.
Credit: @tharunekam. The W40 clause semantics and W93 reverse-unit-propagation
checker certify a contradiction under the negation of the four geometric outcomes.
-/""",prefix,count=1,flags=re.S)
lits=tiered('lit',rows,5,6,128);reasons=tiered('reason',hints,6,7,128)
checker=base[base.index('def db (i : Nat)'):base.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef slice')]
checker=re.sub(r'i - \d+\)',f'i - {n})',checker,count=1);calc,allcalc=shards(n,last+1,24,False)
unsat=f"""theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < {n} → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := {last}) hop inputs (fun i lo hi => {allcalc} i lo (by omega)) {last} (by decide)
  have he : db {last} = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx
  simp at hi
end W241Proof
"""
geom=base[base.index('namespace W241Geom'):base.index('set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ndef source0')]
geom=re.sub(r'def physical : Array Nat := #\[[^\n]+\]\n',array('physical',ids),geom)
units='['+','.join(f'(({a},{b},{c}),{str(t).lower()})' for a,b,c,t in FIXED)+']'
geom,count=re.subn(r'(def units : List W40Rules.Unit := )\[.*?\]',lambda m:m[1]+units,geom,count=1,flags=re.S);assert count==1
built,allsource=shards(0,n,64,True)
finish=f"""theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W241Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ({allsource} i (Nat.zero_le i) hi)
end W241Geom
"""
pub=re.search(r'theorem OMA\.solution\s*:\s*(\S+)\s*:=',x['skeleton'])[1]
final=f"""theorem OMA.solution : {pub} := by
  intro h hp h0 h1 h2 h3 _ hn4 h5 _ hn6 hn7 h89 h10
  have neg (v : Bool) (hv : ¬v = true) : v = false := by
    cases v with
    | false => rfl
    | true => exact False.elim (hv rfl)
  have h4 := neg _ hn4
  have h6 := neg _ hn6
  have h7 := neg _ hn7
  obtain ⟨h8, h9⟩ := h89
  apply W241Geom.finiteOutcome h hp
  intro u hu
  simp only [W241Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with """+' | '.join(['rfl']*len(FIXED))+' <;>\n    first '+' '.join('| exact h'+str(i) for i in range(len(FIXED)))+'\n'
result=(prefix+lits+reasons+checker+calc+unsat+geom+built+finish+final).replace('W241Geom','W99Geom').replace('W241Proof','W99Proof')
assert len(result.encode())<=524288 and not re.search(r'\b(sorry|admit|axiom)\b',result)
Path('output',x['id']+'.lean').write_text(result);print(len(result.encode()),len(ids),n,len(hints));print(final)
