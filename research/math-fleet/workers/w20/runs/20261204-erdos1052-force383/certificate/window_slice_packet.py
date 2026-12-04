"""Compact bounded window forests using exact sibling vectors from subset masks.

The Lean branch equality validates the reconstruction and every proposed child.
The encoder verifies independent reconstruction of each concrete Python state.
"""
import argparse
import json
import hashlib
from graphlib import TopologicalSorter
from math import prod
from generate_window_programs import program,sh,HERE,OUT,residual
from window_forest_packet import BASE,VER

SLICES='''private def siblings (xs : List State) (lo count : ℕ) : List State := (xs.drop lo).take count
private def maskChild (s : State) (T : ℕ) (base : List ℕ) (mask : ℕ) : State :=
  let chosen := (base.zipIdx.filter (fun e => mask.testBit e.2)).map Prod.fst
  let spent := (chosen.map (fun e => (e/64+1)/2^(e%64))).prod
  ⟨chosen.map (fun e => e/64) ++ removeCost spent s.tokens,
    s.exponent + (chosen.map (fun e => e%64)).sum,T⟩
private def siblingVector (s : State) (T : ℕ) (base masks : List ℕ) : List State :=
  masks.map (maskChild s T base)
private theorem slice {b : State → Prop} (v : Validity b) (cs : List State)
    (lo len : ℕ) (code : List ℕ)
    (ok : windowPlan L C code (siblings cs lo len) = true := by decide +kernel) :
    Every b (siblings cs lo len) := group v code _ ok
'''

def mask_edges(s,states,childs):
    ps,v,N=s; bases=[]; lists=[]; preds={}
    for h in childs:
        qs,vv,T=states[h]
        # Derive exactly how many selected values preceded the residual:
        # total added dyadic exponent determines the prefix uniquely.
        total=0; extracted=[]
        for r in qs:
            if total==vv-v:break
            a=((r+1)&-(r+1)).bit_length()-1
            assert 0<a<64 and total+a<=vv-v
            total+=a;extracted.append(64*r+a)
        assert total==vv-v
        for i,x in enumerate(extracted):
            preds.setdefault(x,set()).update(extracted[:i])
        lists.append(extracted)
    base=list(TopologicalSorter(preds).static_order())
    # Each input edge survives exactly the chosen Boolean rows, in order.
    ix={x:i for i,x in enumerate(base)}
    for xs,h in zip(lists,childs,strict=True):
        m=sum(1<<ix[e] for e in xs)
        assert [e for j,e in enumerate(base) if m>>j&1]==xs
        cost=prod((e//64+1)>>(e%64) for e in xs)
        _,rest=residual(cost,ps); qs,vv,T=states[h]
        assert ((tuple(e//64 for e in xs)+rest),v+sum(e%64 for e in xs),T)==states[h]
        bases.append(m)
    return base,bases

def emit(names,k,starts,markers):
    out=[BASE,SLICES,'section','set_option maxRecDepth 100000','set_option maxHeartbeats 0']
    stats=[]
    for label in names:
        code=json.loads((OUT/f'{label}.ops.json').read_text())
        _,states,parents,arities,_=program(sh.ROOTS[label][1],code)
        children=[[] for _ in code];size=[1]*len(code)
        for i in range(1,len(code)):children[parents[i]].append(i)
        for i in reversed(range(1,len(code))):size[parents[i]]+=size[i]
        tag='a' if label=='no281' else 'b';start=(starts or {}).get(label,0)
        gid=0;splits=0;ops=0;max_group=0
        def emit_node(i,sn):
            nonlocal gid,splits,ops,max_group
            splits+=1; kids=children[i];assert size[i]>k
            T=code[i]-1
            base,ms=mask_edges(states[i],states,kids)
            cs='c'+sn; maskbase='b'+sn
            out.append(f'private abbrev {maskbase} : List ℕ := [{",".join(map(str,base))}]')
            out.append(f'private abbrev {cs} := siblingVector {sn} {T} {maskbase} [{",".join(map(str,ms))}]')
            terms=[];start_j=0;length=0
            def flush(p):
                nonlocal gid,ops,max_group,length,start_j
                if start_j==p:return
                data=[z for j in kids[start_j:p] for z in code[j:j+size[j]]]
                assert len(data)==length<=k
                gid+=1;ops+=length;max_group=max(max_group,length)
                g='g'+tag+str(gid)
                n=p-start_j;v='['+','.join(map(str,data))+']'
                # Lean infers the checked slice through the return type;
                # each arithmetic obligation has its own declaration.
                out.append(f'private theorem {g} {{b}} (w : Validity b) : Every b (siblings {cs} {start_j} {n}) := slice w _ _ _ {v}')
                if markers:out.append(f'#print axioms {g}')
                terms.append(g+' w');length=0;start_j=p
            for p,j in enumerate(kids):
                if size[j]>k:
                    flush(p)
                    ss=tag+str(j)
                    # A projected maskChild is the same state used by the proposed CS.
                    out.append(f'private abbrev {ss} := maskChild {sn} {T} {maskbase} {ms[p]}')
                    terms.append('single ('+emit_node(j,ss)+')');start_j=p+1
                else:
                    if length+size[j]>k:flush(p)
                    length+=size[j]
            flush(len(kids));assert terms
            ref='h'+sn;closed=terms[-1]
            for z in terms[-2::-1]:closed=f'join ({z}) ({closed})'
            out.append(f'private theorem {ref} {{b}} (w : Validity b) : ¬b {sn} := branch w {sn} {T} ({closed})')
            if markers:out.append(f'#print axioms {ref}')
            return ref+' w'
        ps,v,n=states[start];sn=tag+str(start)
        out.append(f'private abbrev {sn} : State := ⟨[{",".join(map(str,ps))}],{v},{n}⟩')
        if size[start]<=k:raise ValueError('use a larger benchmark')
        proof=emit_node(start,sn)
        name='exclude'+('No281' if label=='no281' else 'With281')+(str(start) if start else '')
        out.append(f'''theorem {name} (b : State → Prop)
    (l : ∀ s, L s = true → ¬b s) (c : ∀ s T xs, C s T = some xs → b s → ∃ x ∈ xs, b x) :
    ¬b {sn} := by
  let w : Validity b := ⟨l,c⟩
  exact {proof}''')
        if markers:out.append(f'#print axioms {name}')
        assert ops+splits==size[start]
        stats.append(dict(root=label,start=start,nodes=size[start],splits=splits,groups=gid,max_group=max_group,theorem=name))
    out+=['end','end FleetCertificate.WindowForest','']
    return '\n'.join(out),stats

def packet(a):
    names=['no281','with281'] if a.root=='both' else [a.root]
    src,stats=emit(names,a.limit,{names[0]:a.start} if a.start is not None else None,a.markers)
    base=(VER/'window-numeric-five/probe.lean').read_text()
    cut=base.index('/- Executable simultaneous terminal-window search')
    parts=[base[:cut]]+[(HERE/f).read_text().removeprefix('import Mathlib\n') for f in ['WindowSweep.lean','WindowPlan.lean']]
    s='\n\n'.join(parts+[src])
    dst=VER/f'window-slices-{"-".join(names)}-{a.limit}'
    if a.start is not None:dst=dst.with_name(dst.name+f'-at{a.start}')
    dst.mkdir(exist_ok=True)
    (dst/'probe.lean').write_text(s)
    req=json.loads((VER/'window-numeric-five/probe_request.json').read_text())
    req.update(source_sha256=hashlib.sha256(s.encode()).hexdigest(),
        requested_helper_axiom_reports=['FleetCertificate.WindowForest.'+r['theorem'] for r in stats],
        purpose='Validate bounded complete windows in independent kernel declarations. Sibling vectors use checked equality to real output and preserve all subset states and exact order.')
    (dst/'probe_request.json').write_text(json.dumps(req,indent=2)+'\n')
    result=dict(limit=a.limit,roots=stats,data_bytes=len(src.encode()),probe_bytes=len(s.encode()),source_sha256=req['source_sha256'])
    (dst/'manifest.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--root',choices=['no281','with281','both'],default='no281');p.add_argument('--limit',type=int,default=16);p.add_argument('--start',type=int);p.add_argument('--markers',action='store_true');packet(p.parse_args())
