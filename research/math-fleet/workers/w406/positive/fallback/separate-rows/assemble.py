"""Construct the registered unconditional 61 witness with separately stored row certificates."""
from pathlib import Path
import argparse
from collections import Counter
import hashlib,json,re,sys,textwrap
parser=argparse.ArgumentParser(__doc__)
parser.add_argument('folder',type=Path)
parser.add_argument('--two-reduction',type=Path)
parser.add_argument('--rule-template',type=Path)
parser.add_argument('--original',type=Path)
args=parser.parse_args()
p=args.folder;op=p.parent/'opposite';out=p/'Direct61.lean'
table=json.loads((p/'joint-table.json').read_text())
pos=json.loads((p/'positive.json').read_text())['rows']
fc={r['id']:r for r in json.loads((p/'positive-factors.json').read_text())}
common=(args.two_reduction or op/'TwoPositive.lean').read_text()
common=common[common.index('    have fromFinite'):common.index('    change has 42 127')]
core=(args.rule_template or op/'closed_rows.lean.inc').read_text()
for k,v in [('FACTORS',','.join(map(str,table['factors']))),('DIVISORS',','.join(map(str,table['divisors']))),('RECORDS',',\n      '.join(','.join(table['rows'][i:i+12]) for i in range(0,len(table['rows']),12)))]:core=core.replace(k,v)
head=(args.original or p/'Original.lean').read_text().splitlines()[0]
lines=[head,'import Mathlib.Data.Finset.Card','import Mathlib.Data.Finset.Prod','import Mathlib.Data.Fintype.Fin','',
 '/-! A closed witness for the level-45 finite prime-61 state. TheBarLab introduced the',
 'registered recurrence. W43 and W36 supplied the search, W114 the original priced',
 'forest, and W406 the finer dyadic prices, proper factors, and independent row checks. -/',
 '','open Finset','namespace MathFleet.W406.Outer61Rows','']
transparent={'Family','v','step','valid','has','composite','tuple','finite','scalar','mersenne','special','price','edge','ok','attained','successors'}
def globalize(s):
    s=textwrap.dedent(s)
    def rep(m):
        kind,name=m[1],m[2]
        word='theorem' if kind=='have' else ('abbrev' if name in transparent else 'def')
        return 'private '+word+' '+name
    return re.sub(r'^(let|have) (\w+)',rep,s,flags=re.M)
lines.append(globalize(common))
lines.append(globalize(core[:core.index('    WINDOWS')]).rstrip())
lines+=['','private def certify (i : ℕ) (h : PLift (@decide (ok i) (dOk i) = true) := by',
 '    constructor','    set_option maxRecDepth 131072 in','      set_option maxHeartbeats 100000000 in decide +kernel) : PLift (@decide (ok i) (dOk i) = true) := h','','noncomputable section','']
n=len(table['rows'])
for i in range(n):lines.append(f'private def c{i} := certify {i}')
prev='beginRows'
for i in range(0,n,12):
    term=prev
    for k in range(i,min(n,i+12)):term=f'row ({term}) c{k}.down'
    stop=min(i+12,n);prev='rows'+str(stop);lines.append(f'private theorem {prev} : ∀ i<{stop}, ok i :=\n  {term}')
s=core[core.index('    let attained'):core.index('    have h3 :')]
lines+=['',globalize(s.replace('ROWCOUNT',str(n)).replace('LAST',prev))]
def st(r):return f"{r['l']} {r['b']} {r['c']} {r['D']} "+'{'+','.join(map(str,r['X']))+'}'
def tup(r):return f"({r['b']},{r['c']},{r['D']},"+'{'+','.join(map(str,r['X']))+'})'
nodes={r['id']:r for r in pos}
for r in pos:
    i=r['id'];lines+=['',f'private theorem n{i} : has {st(r)} := by']
    if r.get('zero'):
        ix=table['roots'][str(i)];fs=','.join(map(str,r['X']));x='['+fs+']';q='{'+fs+'}'
        lines += [f'  have actual := allRows {ix} (by decide)',f"  change has {r['l']} {r['b']} 0 {r['D']} ({x} : List ℕ).toFinset at actual",f'  have same : ({x} : List ℕ).toFinset = ({q} : Finset ℕ) := by decide','  exact same ▸ actual']
        continue
    w=r['witness'];freq=Counter(w['costs']);mode=freq.most_common(1)[0][0]
    cst=''.join(f'if f={f} then {a} else ' for f,a in zip(r['X'],w['costs']) if a!=mode)
    pp=(f'(fun f => (({cst}{mode}) : ℚ)/{w["scale"]})' if cst else f'(fun _ => ({mode}/{w["scale"]} : ℚ))')
    descendants=r['edges'];collection='{'+','.join(tup(nodes[x]) for x in descendants)+'}' if descendants else '∅'
    ds='['+','.join(map(str,fc[i]['divisors']))+']';ss=st(r).split(' ',1)[1]
    lines += [f'  refine checked {r["l"]-1} {ss} {w["z"]} {w["H"]} {w["e"]}',f'    {pp} ({w["rate"]}/{w["scale"]} : ℚ)',f'    {ds} {collection} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_']
    finite=['  · refine fromFinite _ _ (fun k j U => ?_) ?_','    · infer_instance','    · decide +kernel']
    lines+=finite+finite
    if not descendants and w['z']==r['b']+1:
        lines+=['  · intro k j U hU','    dsimp only [v]','    intro hk hlo hhi hx','    omega']
    else:lines+=finite
    lines+=['  · intro t member']
    if descendants:
        lines+=['    simp only [Finset.mem_insert,Finset.mem_singleton] at member','    rcases member with '+' | '.join('rfl' for _ in descendants)]
        for x in descendants:lines.append('    '+('· ' if len(descendants)>1 else '')+f'exact n{x}')
    else:lines+=['    exact False.elim ((Finset.notMem_empty _) member)']
root=nodes[28]
lines+=['','end','',f'theorem witness : has {st(root)} := n28','','end MathFleet.W406.Outer61Rows','',f"theorem OMA.solution : OMA.{head.split('.')[-1]}.H2 := by",'  exact MathFleet.W406.Outer61Rows.witness','']
source='\n'.join(lines)
prefix='set_option maxRecDepth 131072 in\nset_option maxHeartbeats 100000000 in\n'
source=re.sub(r'^(private (?:def records|theorem (?:n[0-9]+|allRows))\b)',lambda m:prefix+m[0],source,flags=re.M)
buf=source.encode();assert len(buf)<=524288 and not re.search(rb'\b(sorry|admit|native_decide|axiom)\b',buf)
out.write_bytes(buf);print(json.dumps(dict(bytes=len(buf),git_blob=hashlib.sha1(b'blob '+str(len(buf)).encode()+b'\0'+buf).hexdigest(),sha256=hashlib.sha256(buf).hexdigest(),zero_decisions=n,positive_states=len(fc),total_states=n+len(fc),zero_roots=table['roots'],parent=head),indent=2))
