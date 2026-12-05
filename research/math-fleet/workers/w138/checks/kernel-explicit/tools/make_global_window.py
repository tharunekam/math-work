"""Bind the projected RUP computations to the literal and clause numbering of the actual finite proof."""
from pathlib import Path
import gzip,json,sys
from recore import SOURCE,SEED,parse_row
from hashlib import sha256
part=Path(__file__).resolve().parent
out=part/'projection'
off=int(sys.argv[1]);width=int(sys.argv[2])
trace=[parse_row(line) for line in gzip.decompress(SEED.read_bytes()).decode().splitlines()]
original={i:tuple(map(int,c.split()[:-1])) for i,c in enumerate(SOURCE.read_text().splitlines()[1:],1)}
base=len(original)
used=sorted({j for _,_,hs in trace for j in hs if j<=base})
rows={**original,**{i:tuple(c) for i,c,_ in trace}}
order=used+[i for i,_,_ in trace]
offset={j:i for i,j in enumerate(order)}
global_vars=sorted({abs(x) for j in order for x in rows[j]})
dense={v:i for i,v in enumerate(global_vars)}
start=len(used)+off;stop=start+min(width,len(trace)-off)
active=trace[off:off+width]
touched=sorted({j for i,c,hs in active for j in [i,*hs]},key=offset.get)
def arr(xs):return '['+','.join(map(str,xs))+']'
def encode(c,m):return [2*m[abs(x)]+int(x>0) for x in c]
def numeric(j):
    s=encode(rows[j],dense)
    return s if j<=base else sorted(s)
group=f'Window{off}x{width}'
sparse='Actual'+group
ann=['prelude','import ProjectRow','',f'namespace {sparse}','', 'def db (i : Nat) : List Nat :=']
# A balanced decision tree makes closed lookups lightweight, while absent row IDs are deliberately unspecified.
def emit(ids):
    if not ids:return '[]'
    if len(ids)==1:
        j=ids[0];return f'(if i = {offset[j]} then {arr(numeric(j))} else [])'
    k=len(ids)//2
    return f'(if i < {offset[ids[k]]} then {emit(ids[:k])} else {emit(ids[k:])})'
ann+=[emit(touched),'',f'end {sparse}','']
(out/(sparse+'.lean')).write_text('\n'.join(ann))
for dbmod,db,kind in [(sparse,f'{sparse}.db','Sparse'),('W138Raw','W93Proof.db','Global')]:
    ns=kind+group
    lines=['prelude','import ProjectRow',f'import {dbmod}','',f'namespace {ns}','','open W93Rup W138Projection','']
    for t,(idx,cl,hs) in enumerate(active):
        j=off+t
        local_vars=sorted({abs(l) for c in [cl,*[rows[i] for i in hs]] for l in c})
        local={v:i for i,v in enumerate(local_vars)}
        preds='['+','.join(arr(encode(rows[i],local)) for i in hs)+']'
        lines += [f'def vars{j} : List Nat := {arr([dense[v] for v in local_vars])}',f'def ids{j} : List Nat := {arr([offset[i] for i in hs])}',
                  f'def hints{j} : List Clause := {preds}',f'def claim{j} : Clause := {arr(encode(cl,local))}',
                  'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
                  f'theorem step{j} (p : Nat → Prop) (opposite : ∀ l, p l → ¬p (flip l))',
                  f'    (earlier : ∀ i, i < {start+t} → Satisfied p ({db} i)) : Satisfied p ({db} {start+t}) :=',
                  f'  global_row_covers {db} {start+t} (fun i => ids{j}.getD i 0) (fun i => vars{j}.getD i 0)',
                  f'    hints{j} claim{j} (by decide +kernel) (by decide +kernel) (by decide +kernel) p opposite earlier','']
    lines += [f'theorem verified_through (p : Nat → Prop) (opposite : ∀ l, p l → ¬p (flip l))',
              f'    (previous : ∀ i, i < {start} → Satisfied p ({db} i)) :',
              f'    ∀ i, i < {stop} → Satisfied p ({db} i) := by',
              f'  apply prefix_of_rows {db} {start} {stop} p previous','  intro j lo hi earlier']
    for t in range(len(active)-1):
        lines.extend([f'  by_cases atRow : j = {start+t}',f'  · subst j; exact step{off+t} p opposite earlier'])
    lines.extend([f'  have eq : j = {stop-1} := by omega',f'  subst j; exact step{off+len(active)-1} p opposite earlier','',f'end {ns}', '']+
                 [f'#print axioms {ns}.step{off+t}' for t in range(len(active))]+[f'#print axioms {ns}.verified_through',''])
    (out/(ns+'.lean')).write_text('\n'.join(lines))
meta=dict(original_lrat_sha256=sha256(gzip.decompress(SEED.read_bytes())).hexdigest(),first=start,stop=stop,canonical_indices=[offset[i] for i in touched],dense_literal_variables=len(dense),input_count=len(used))
(out/(group+'.json')).write_text(json.dumps(meta,indent=2)+'\n')
print(meta['first'],meta['stop'],len(touched),flush=True)
