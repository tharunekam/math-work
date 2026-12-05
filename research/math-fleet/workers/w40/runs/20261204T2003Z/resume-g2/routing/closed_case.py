"""Build a kernel certificate of the original numerical CNF via the port-interpretation theorem."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
from routing import Circuit,branches,read_cnf,bitmask

p=argparse.ArgumentParser(description=__doc__)
for key in ('cnf','tree','lean','out','receipt'):p.add_argument(key,type=Path)
a=p.parse_args();out=a.out.resolve();out.mkdir(exist_ok=True,parents=True)
here=Path(__file__).resolve().parent
clauses=read_cnf(a.cnf);c=Circuit(clauses);ts=list(map(int,a.tree.read_text().split()));paths=list(branches(ts))
N,W,B=c.n,c.width,len(paths); K=max(abs(l) for row in clauses for l in row).bit_length()
zonebits=max(1,(B-1).bit_length());steps=max(c.refute(x) for x in paths)-1
slots=[x for row in clauses for x in (row+[0]*4)[:4]]+[0]*(N-4*len(clauses))
def code(var,sign,z):return ((z<<K | var)<<1)|int(sign)
labels=[code(abs(x),bool(port)^(x<0),z) for z in range(B) for x in slots for port in range(2)]
planes=[bitmask(W*B,(i for i,l in enumerate(labels) if l>>bit&1)) for bit in range(1+K+zonebits)]
def tag(var,b,z):return f'⟨{var},{str(b).lower()},{z}⟩'
def item(l):return f'⟨{abs(l)},{str(l>=0).lower()}⟩'
s=['import PackedTag','','namespace W40ClosedRoute','open W40BitRoute',
 'def net : List Stage := ['+','.join(f'({d},{mask:#x})' for d,mask in c.sw)+']',
 'def copies : List Stage := ['+','.join(f'({d},{mask:#x})' for d,mask in c.spread)+']',
 f'def single : Circuit := ⟨net,net.reverse,copies,{c.negative:#x},{c.padding:#x},{c.starts:#x}⟩',
 f'def k := repeatCircuit (((2:Nat)^({W}*{B})-1)/(2^{W}-1)) single',
 'def labels : List Nat := ['+','.join(map(hex,planes))+']', f'def valTag := readTag {K}',
 'def sourceRows : List (Nat × Four) := [',
 ',\n'.join(f'({i},⟨'+','.join(map(item,(row+[0]*4)[:4]))+'⟩)' for i,row in enumerate(clauses)),']',
 f'def cells : List Cell := (List.range {B}).flatMap fun z => sourceRows.map fun (i,r) => ⟨z*{W}+8*i,z,r⟩',
 f'def padded : List Nat := (List.range {B}).flatMap fun z => ['+','.join(str(2*j) for j,l in enumerate(slots[:4*len(clauses)]) if l==0)+f'].map (fun i => z*{W}+i)',
 'def flags : List (List Bool) := ['+','.join('['+','.join(str(bool(code(abs(l),l>0,z)>>bit&1)).lower() for bit in range(1+K+zonebits))+']' for z,path in enumerate(paths) for l in path)+']',
 'def expected : List Tag := ['+','.join(tag(abs(l),l>0,z) for z,path in enumerate(paths) for l in path)+']',
 'theorem flags_correct : flags.map valTag = expected := by decide +kernel',
 f'def base := (2:Nat)^{W*B}-1', 'def seed := forward k.ascending (swapSigns (initialFacts base labels flags) k.negative)']
def test(name,goal):
    s.extend(['set_option maxHeartbeats 50000000 in','set_option maxRecDepth 65536 in',f'theorem {name} : {goal} := by decide +kernel'])
test('goodLayout','layoutCheck k labels = true')
test('goodStarts','k.starts = positions Cell.start cells')
test('goodPads','k.padding = positions id padded')
test('goodPadLabels','padded.all (fun i => let t := valTag (signature labels i); (t.key == 0) && (t.sign == false)) = true')
test('goodCells',f'cells.all (verifies (fun i => valTag (signature labels i)) {W}) = true')
test('checked',f'run k {W} {B} {steps} seed = true')
s+=['theorem rejects (v : Nat → Bool) (lane : Nat) (idx : lane < '+str(B)+')',
   '    (satisfies : ∀ r ∈ sourceRows, models v r.2)',
   '    (known : ∀ t ∈ expected, meaning v lane t) : False := by',
   '  have l := checkedLayout k labels goodLayout',
   '  apply from_cells l idx cells goodStarts goodCells v _ _ _ checked',
   '  · intro c hc','    obtain ⟨z,_,hc1⟩ := List.mem_flatMap.mp hc',
   '    obtain ⟨⟨i,r⟩,hsource,eqc⟩ := List.mem_map.mp hc1','    subst c','    exact satisfies (i,r) hsource',
   '  · rw [goodPads]',f'    exact pad_valid v lane {K} labels padded goodPadLabels',
   '  · apply canonical_seed l','    change ∀ t ∈ flags.map valTag, meaning v lane t','    rw [flags_correct]','    exact known']
for z,path in enumerate(paths):
    binds=' '.join(f'(s{i} : v {abs(l)} = {str(l>0).lower()})' for i,l in enumerate(path))
    s += [f'theorem branch{z} (v : Nat → Bool) {binds} (sat : ∀ r ∈ sourceRows, models v r.2) : False := by',
      f'  apply rejects v {z} (by decide) sat','  intro t ht',
      '  simp only [expected,List.mem_cons,List.not_mem_nil,or_false] at ht',
      '  rcases ht with '+' | '.join('rfl' for path1 in paths for _ in path1),
      '  all_goals simp_all [meaning,atomValue]']
s+=['theorem unsat (v : Nat → Bool) (sat : ∀ r ∈ sourceRows, models v r.2) : False := by']
it=iter(ts);ids=iter(range(B))
def emit(depth,indent,args):
    l=next(it)
    if l==0:
        s.append(indent+f'exact branch{next(ids)} v '+' '.join(args)+' sat');return
    e='s'+str(depth)
    s.append(indent+f'cases {e} : v {abs(l)} with')
    # Input first follows the signed branch. Lean case blocks may appear in either order.
    for b in [l>0,l<0]:
        s.append(indent+'| '+str(b).lower()+' =>')
        emit(depth+1,indent+'  ',args+[e])
emit(0,'  ',[]);s+=['end W40ClosedRoute','#print axioms W40ClosedRoute.unsat','']
(out/'ClosedCase.lean').write_text('\n'.join(s))
# Isolate the closed computations so each certificate has an exact diagnostic
# and the kernel can release temporary expressions between imports.
check_names=['goodLayout','goodStarts','goodPads','goodPadLabels','goodCells','checked']
text='\n'.join(s)
begin=text.index('set_option maxHeartbeats')
end=text.index('theorem rejects')
header=text[:begin]
tail=text[end:]
import re
chunks=re.split(r'(?=set_option maxHeartbeats)',text[begin:end])[1:]
(out/'RouteData.lean').write_text(header+'end W40ClosedRoute\n')
mods=['RouteData']
for n,body in zip(check_names,chunks,strict=True):
    name='Check'+n[0].upper()+n[1:]
    pre='import RouteData\n'
    if n=='goodCells':
        # Short checks avoid retaining the expansions of every label at every port.
        step=32
        count=B*len(clauses)
        offsets=list(range(0,count,step))
        pages=[]
        pred=f'(verifies (fun i => valTag (signature labels i)) {W})'
        for j in range(0,len(offsets),4):
            page=f'CellPage{j//4:03}'
            block=['import RouteData','namespace W40ClosedRoute','open W40BitRoute',
                   'set_option maxRecDepth 65536','set_option maxHeartbeats 50000000']
            for h in offsets[j:j+4]:
                block.append(f'theorem cells{h} : ((cells.drop {h}).take {step}).all {pred} = true := by decide +kernel')
            (out/(page+'.lean')).write_text('\n'.join(block+['end W40ClosedRoute','']))
            pages.append(page)
        mods.extend(pages)
        pre+='import CellSegments\n'+''.join('import '+m+'\n' for m in pages)
        proof=['  change (cells.drop 0).all _ = true']
        for h in offsets:
            proof.append(f'  apply all_after cells _ {h} {step} cells{h}')
        proof.append('  decide +kernel')
        body=body.replace('by decide +kernel','by\n'+'\n'.join(proof))
    (out/(name+'.lean')).write_text(pre+'namespace W40ClosedRoute\nopen W40BitRoute\n'+body+'end W40ClosedRoute\n')
    mods.append(name)
(out/'ClosedCase.lean').write_text(''.join('import '+m+'\n' for m in mods)+'namespace W40ClosedRoute\nopen W40BitRoute\n'+tail)
mods.append('ClosedCase')
sha=lambda p:sha256(p.read_bytes()).hexdigest()
env=dict(os.environ,LEAN_PATH=str(out)+':'+os.environ.get('LEAN_PATH',''));rs=[]
for name in ['BitRoute','BatchRoute','WireProof','PortSemantics','NoConflict','Labels','RouteSound','RowMeaning','SeedLabels','CheckedLayout','PackedTag','CellSegments']+mods:
    src=out/(name+'.lean')
    if name not in mods:shutil.copyfile(here/src.name,src)
    cmd=[str(a.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',name+'.olean',name+'.lean']
    start=time.monotonic();r=subprocess.run(cmd,cwd=out,env=env,capture_output=True,text=True)
    rec=dict(module=name,command=cmd,exit_code=r.returncode,elapsed_seconds=round(time.monotonic()-start,3),stdout=r.stdout,stderr=r.stderr,
             source_sha256=sha(src),source_bytes=src.stat().st_size,olean_sha256=sha(out/(name+'.olean')) if not r.returncode else None)
    rs.append(rec);(out/(name+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
    if r.returncode or 'warning:' in r.stdout or 'sorryAx' in r.stdout:break
a.receipt.write_text(json.dumps(dict(complete=len(rs)==12+len(mods) and all(q['exit_code']==0 and 'warning:' not in q['stdout'] and 'sorryAx' not in q['stdout'] for q in rs),scope='Kernel proof of unsatisfiability of the complete input DIMACS CNF from the batched routing arithmetic, including all terminal assignments and the geometric clause interface.',cnf_sha256=sha(a.cnf),tree_sha256=sha(a.tree),
    compiler=subprocess.check_output([a.lean,'--version'],text=True).strip(),checks=rs),indent=2)+'\n');print([(r['module'],r['exit_code'],r['elapsed_seconds'],r['stdout'][:150]) for r in rs])
if len(rs)!=12+len(mods) or any(r['exit_code'] for r in rs):raise SystemExit(1)
