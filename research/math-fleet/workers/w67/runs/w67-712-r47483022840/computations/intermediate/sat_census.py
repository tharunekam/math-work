"""CNF and LRAT generation for labeled degree-cut census obligations.

The witness dictionary distinguishes a present pair bit and a cardinality
threshold on a specific ordered list. Each CNF gate is interpreted by
FleetHelpers.CardinalityCNF. Clause numbers below use DIMACS conventions.
"""
from pathlib import Path
import argparse,json,subprocess
from itertools import combinations

def make_model(n,old,goal,listed):
    pairs=list(combinations(range(n),2))
    edges=[t for i,t in enumerate(combinations(range(n),3)) if old>>i&1]
    want=goal-len(edges)
    idx={p:i for i,p in enumerate(pairs)}
    missing=[tuple(idx[p] for p in combinations(t,2)) for t in edges]
    missing += [tuple(i for i in range(len(pairs)) if m>>i&1) for m in listed]
    full=tuple(range(len(pairs)))
    requirements=[('someMissing',l) for l in missing]
    requirements += [('atLeast',full,want),('atMost',full,want)]
    for v in range(n):
        star=tuple(i for i,p in enumerate(pairs) if v in p)
        requirements.append(('atLeast',star,max(0,want-sum(v in t for t in edges))))
    count=lambda xs,k:('threshold',xs,k)
    bits=lambda i:('bit',i)
    gates=[];clauses=[];seen=set();wire_ids={}
    def clause(*lits):
        result=[]
        for w,sign in lits:
            i=wire_ids.setdefault(w,len(wire_ids)+1)
            result.append(i if sign else -i)
        return result
    def visit(xs,k):
        key=(xs,k)
        if key in seen:return
        seen.add(key);y=count(xs,k)
        if k==0:
            gates.append(('zero',xs));clauses.append(clause((y,True)));return
        if not xs:
            gates.append(('empty',k-1));clauses.append(clause((y,False)));return
        x,tail=xs[0],xs[1:]
        visit(tail,k);visit(tail,k-1)
        gates.append(('step',x,tail,k-1))
        s,t,b=count(tail,k),count(tail,k-1),bits(x)
        clauses.extend([clause((s,False),(y,True)),clause((b,False),(t,False),(y,True)),
                        clause((y,False),(s,True),(b,True)),clause((y,False),(s,True),(t,True))])
    for tag,xs,*ks in requirements:
        if tag!='someMissing':visit(xs,ks[0]+int(tag=='atMost'))
    for tag,xs,*ks in requirements:
        if tag=='someMissing':clauses.append(clause(*((bits(i),False) for i in xs)))
        else:clauses.append(clause((count(xs,ks[0]+int(tag=='atMost')),tag=='atLeast')))
    return dict(wires=list(wire_ids),clauses=clauses,gates=gates,requirements=requirements,
                n=n,old=str(old),goal=goal,want=want,listed=[str(m) for m in listed])

def solve(model, dest, cadical):
    dest.mkdir(parents=True,exist_ok=True)
    (dest/'model.json').write_text(json.dumps(model,separators=(',',':'))+'\n')
    cnf='p cnf %d %d\n'%(len(model['wires']),len(model['clauses']))
    cnf+=''.join(' '.join(map(str,row))+' 0\n' for row in model['clauses'])
    (dest/'model.cnf').write_text(cnf)
    cmd=[str(cadical),'--lrat','--no-binary','--quiet',str(dest/'model.cnf'),str(dest/'proof.lrat')]
    run=subprocess.run(cmd,capture_output=True,text=True)
    (dest/'run.json').write_text(json.dumps(dict(command=cmd,exit=run.returncode,stdout=run.stdout,stderr=run.stderr),indent=2)+'\n')
    if run.returncode!=20 or 's UNSATISFIABLE' not in run.stdout: raise RuntimeError(str(run))
    return {'variables':len(model['wires']),'clauses':len(model['clauses']),'proof_bytes':(dest/'proof.lrat').stat().st_size}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('certificate',type=Path);ap.add_argument('directory',type=Path);ap.add_argument('cadical',type=Path)
    a=ap.parse_args();c=json.loads(a.certificate.read_text())
    print(json.dumps(solve(make_model(c['n'],int(c['base']),c['goal'],list(map(int,c['listed']))),a.directory,a.cadical.resolve())))
