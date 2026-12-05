"""Generate ordinary RUP equations and their globally shared, source-rooted Lean consequence proofs."""
from pathlib import Path
import argparse,hashlib,json
from collections import defaultdict
p=argparse.ArgumentParser()
p.add_argument('cnf',type=Path);p.add_argument('proof',type=Path);p.add_argument('dir',type=Path)
p.add_argument('--size',type=int,default=64);p.add_argument('--first',type=int,default=0);p.add_argument('--pages',type=int,default=1)
p.add_argument('--all-inputs',action='store_true')
args=p.parse_args();dst=args.dir
def refs():
    r=[]
    for d in range(1,204):
        for a in range(204):
            if a+2*d<204:r.append(f'redClause {a} {d} (by decide) (by decide)')
    for d in range(1,204):
        for a in range(204):
            if a+16*d<204:r.append(f'blueClause {a} {d} (by decide) (by decide)')
    for i in range(205):
        r.append(f'zeroClause {i}')
        for k in range(17):
            if i<k+1:r.append(f'rangeClause {i} {k+1} (by decide) (by decide)')
            r.append(f'monotoneClause {i} {k} (by decide)')
    for i in range(204):
        for k in range(17):
            for j in range(4):r.append(f'((changes {i} ⟨{k},by decide⟩)[{j}]?.getD (zeroClause 0))')
    r.append('capClause')
    for s in range(188):
        for k in range(17):r.append(f'rowCountClause {s} {k} (by decide) (by decide)')
    return r

geom=refs()
variables=json.loads((dst/'variables.json').read_text());rank={g:i for i,g in enumerate(variables)}
def local_codes(c):return {2*rank[abs(x)-1]+int(x>0) for x in c}
def clause(c):return '['+','.join(f'({rank[abs(x)-1]},{str(x>0).lower()})' for x in c)+']'
def global_mask(g):return f'GMask{g//1024:03}'
def initial_module(g):return f'GInitial{g//80:03}'
def num_module(i):return f'GNumeric{i:04}'
def link_module(i):return f'GLink{i:04}'
with args.cnf.open() as f:
    assert next(f).strip()=='p cnf 7380 32414'
    original={i:tuple(map(int,l.split()))[:-1] for i,l in enumerate(f,1)}
assert len(original)==len(geom)==32414
db={};ordinals={};manifest=[];used=set();models={}
def word(g):
    if g not in db:db[g]=sum(1<<j for j in local_codes(original[g]))
    return db[g]
def emit(page,steps):
    if page<args.first or page>=args.first+args.pages:return
    ids={g for g,_ in steps}|{h for _,hs in steps for h in hs}
    inputs={h for _,hs in steps for h in hs if h<=len(original)};used.update(inputs)
    prev={ordinals[h]//args.size for _,hs in steps for h in hs if h>len(original) and ordinals[h]//args.size<page}
    nummod=num_module(page);linkmod=link_module(page)
    A=['import ScheduledRup']+['import '+n for n in sorted({global_mask(g) for g in ids})]+['','namespace Green17GlobalNumbers','open Green17PackedRup Green17GlobalMasks','set_option maxHeartbeats 0','set_option maxRecDepth 100000','']
    B=['import GlobalVars','import '+nummod]+['import '+n for n in sorted({initial_module(h) for h in inputs}|{link_module(i) for i in prev})]+['','namespace Green17GlobalDerivation','open Green17PackedRup Green17GlobalMasks Green17Direct204 Green17Prefix204','set_option maxHeartbeats 0','set_option maxRecDepth 100000','']
    for g,hs in steps:
        frozen=word(g);pairs=[];closed=False
        for i,h in enumerate(hs):
            live=word(h)&~frozen
            if live==0:
                assert i+1==len(hs);unit=0;closed=True
            else:
                assert live&(live-1)==0;unit=live.bit_length()-1
                frozen|=1<<(unit^1)
            pairs.append(f'(m{h},{unit})')
        assert closed
        A += [f'private def r{g} : List (Nat × Nat) := ['+','.join(pairs)+']',
              f'theorem check{g} : scheduled m{g} r{g}=true := by decide +kernel',
              f'theorem run{g} : run m{g} ['+','.join(f'm{h}' for h in hs)+f']=true := scheduled_implies_run _ _ check{g}']
        facts=[f'({"init" if h<=len(original) else "fact"}{h} f model)' for h in hs]
        evidence='('+''.join('Rows.cons '+h+' (' for h in facts)+'Rows.nil'+')'*len(facts)+')'
        B += [f'theorem fact{g} (f : Nat → Bool) (model : LocalModel f) : Satisfied (valuation f) m{g} :=',
              f'  infer _ (Green17GlobalMasks.opposite f) m{g} _ {evidence} Green17GlobalNumbers.run{g}']
    g=steps[-1][0]
    A += [f'#print axioms run{g}','end Green17GlobalNumbers','']
    B += [f'#print axioms fact{g}']
    if word(g)==0:
        assert g==211485
        B += ['','theorem no_sparse_model (f : Nat → Bool) (model : LocalModel f) : False := by',
              f'  obtain ⟨j,bit,_⟩ := fact{g} f model','  change (0 : Nat).testBit j=true at bit','  simp at bit','#print axioms no_sparse_model']
    B += ['end Green17GlobalDerivation','']
    for name,lines in [(nummod,A),(linkmod,B)]:(dst/(name+'.lean')).write_text('\n'.join(lines))
    manifest.append({'page':page,'first':steps[0][0],'last':g,'steps':len(steps),'hints':sum(len(h) for _,h in steps),'initial_modules':sorted({initial_module(h) for h in inputs}),'mask_modules':sorted({global_mask(g) for g in ids}),'prior_pages':sorted(prev),'numeric_bytes':(dst/(nummod+'.lean')).stat().st_size,'link_bytes':(dst/(linkmod+'.lean')).stat().st_size})
bucket=[];page=0
with args.proof.open() as f:
    for ordinal,line in enumerate(f):
        row=list(map(int,line.split()));g=row[0];j=row.index(0,1)
        db[g]=sum(1<<k for k in local_codes(row[1:j]));ordinals[g]=ordinal;hs=row[j+1:-1]
        if args.all_inputs:used.update(h for h in hs if h<=len(original))
        bucket.append((g,hs))
        if len(bucket)==args.size:
            emit(page,bucket);bucket=[];page+=1
            if not args.all_inputs and page>=args.first+args.pages:break
    if bucket:emit(page,bucket)
originals=defaultdict(list)
for g in sorted(used):originals[initial_module(g)].append(g)
for name,gs in originals.items():
    M=['import GlobalVars']+['import '+n for n in sorted({global_mask(g) for g in gs})]+['','namespace Green17GlobalDerivation','open Std.Sat Green17Prefix204 Green17GlobalMasks Green17Direct204 Green17PackedRup','set_option maxHeartbeats 0','set_option maxRecDepth 100000','']
    for g in gs:
        M += [f'private def local{g} : CNF.Clause Nat := '+clause(original[g]),f'private def origin{g} : CheckedClause := '+geom[g-1],
              f'theorem init{g} (f : Nat → Bool) (model : LocalModel f) : Satisfied (valuation f) m{g} :=',
              f'  (binding emb local{g} origin{g}.clause m{g} (by decide +kernel) (by decide +kernel) (assignment f)).mpr (origin{g}.sound f model)']
    M += [f'#print axioms init{gs[-1]}','end Green17GlobalDerivation','']
    (dst/(name+'.lean')).write_text('\n'.join(M))
spec={'size':args.size,'first':args.first,'pages':manifest,'original_inputs':len(used),'initial_modules':len(originals)}
(dst/f'global-pages-{args.first}-{len(manifest)}.json').write_text(json.dumps(spec,separators=(',',':'))+'\n')
print({'first':args.first,'count':len(manifest),'steps':sum(x['steps'] for x in manifest),'hints':sum(x['hints'] for x in manifest),'numeric_bytes':sum(x['numeric_bytes'] for x in manifest),'link_bytes':sum(x['link_bytes'] for x in manifest),'original_inputs':len(used),'input_modules':len(originals)},flush=True)
