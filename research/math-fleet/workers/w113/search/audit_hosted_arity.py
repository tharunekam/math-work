"""Authenticate every module and connect every Lean proof to its two signed child contexts."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys


def valid_split(cell,node,row):
    return len(row)==13 and (set(row)=={-1,1} or (cell==0 and node==0 and row==[1]*13))


def verify_mass_normalizer(cond,kids,negative_total):
    if cond.get(0)!=(1,)*13:return False
    n=kids[0]['negative']
    assert n in negative_total and n not in cond, 'the impossible negative side of total mass must have a negative-total leaf'
    return True


def audit(path):
    if sys.flags.optimize:raise RuntimeError('exact check requires enabled assertions')
    m=json.loads((path/'manifest.json').read_bytes())
    ns=m['namespace'];label=ns.split('.')[-1];cell=int(label[1:])
    assert ns==f'W113Vega13.C{cell:02}'
    def module(name):
        key=name+'.lean'
        raw=(path/key).read_bytes()
        assert hashlib.sha256(raw).hexdigest()==m['file_sha256'][key]
        s=raw.decode()
        assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|implemented_by)\b',s),key
        return s
    root=module(m['context']);assert root.startswith('import H1Bridge\n') and re.search(f'^def t0 := roots {cell} true$',root,re.M)
    cond={};kids={};ctx={0}
    for line in root.splitlines():
        if z:=re.fullmatch(r'def l(\d+) : Linear 13 := !\[([-0-9,]+)\]',line):
            n=int(z[1]);row=[int(v) for v in z[2].split(',')]
            assert n in ctx and n not in cond and valid_split(cell,n,row);cond[n]=tuple(row);kids[n]={}
        if z:=re.fullmatch(r'def t(\d+) := AffineClosure\.(positive|negative) t(\d+) l(\d+)',line):
            node,sign,parent,i=int(z[1]),z[2],int(z[3]),int(z[4])
            assert parent==i and parent in cond and sign not in kids[parent] and node not in ctx
            ctx.add(node);kids[parent][sign]=node
    assert all(set(p)=={'positive','negative'} for p in kids.values())
    declared=set();verdict=set();negative_total=set();count=0;policies=0;empty=0;arity=[]
    for name,sub in m['modules'].items():
        s=module(name);assert re.findall(r'^import (\w+)$',s,re.M)==[m['context']]
        ids=[]
        for z in re.finditer(r'^namespace '+re.escape(ns)+r'\.N(\d+)\n(.*?)^end '+re.escape(ns)+r'\.N\1$',s,re.M|re.S):
            n=int(z[1]);body=z[2];ids.append(n)
            assert n not in declared and n in ctx and n not in cond
            declared.add(n);assert re.search(f'^theorem conclusion : AffineWireTree.Solves t{n} goal := by$',body,re.M)
            p=re.search(r'^def p : Fin (\d+) → CachedRows.Data := !\[(.*)\]$',body,re.M)
            if p:
                k=int(p[1]);assert k>0 and k==len(re.findall(r'⟨[^⟩]*⟩',p[2]))
                assert all(re.search(r'^theorem '+t+r' : [^\n]+ := by decide \+kernel$',body,re.M) for t in ['pos','caps','bound','energy'])
                assert 'exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)' in body
                policies+=k;arity.append(k)
            else:
                assert 'def witness :' in body and 'by decide +kernel' in body
                if f'theorem certificate : check t{n} .negativeTotal witness = true := by decide +kernel' in body:negative_total.add(n)
                empty+=1
        assert ids==sub['leaves']
    final=module(m['entry'])
    assert re.findall(r'^import (\w+)$',final,re.M)==list(m['modules'])
    for line in final.splitlines():
        if not line.startswith('theorem solve') or line.startswith('theorem solved'):continue
        if z:=re.fullmatch(r'theorem solve(\d+) : AffineWireTree.Solves t\1 goal := N\1.conclusion',line):
            n=int(z[1]);assert n in declared and n not in verdict;verdict.add(n)
        else:
            z=re.fullmatch(r'theorem solve(\d+) : AffineWireTree.Solves t\1 goal := AffineWireTree.combine t\1 l\1 goal solve(\d+) solve(\d+)',line)
            assert z,line
            n,a,b=map(int,z.groups());assert n in kids and n not in verdict and a in verdict and b in verdict and kids[n]=={'positive':a,'negative':b}
            count+=1;verdict.add(n)
    assert verdict==ctx and declared==ctx-cond.keys() and count==len(kids)==len(declared)-1
    assert re.search(f'^theorem solved : ChildRouter.SolvesCell {cell} := CanonicalCaseTable.transfer {cell} true solve0$',final,re.M)
    assert re.search(r'^#print axioms '+re.escape(ns)+r'\.solved$',final,re.M)
    normalized=verify_mass_normalizer(cond,kids,negative_total)
    return {**({'known_total_mass_gate':True} if normalized else {}),'cell':cell,'theorem':ns+'.solved','target':f'ChildRouter.SolvesCell {cell}','entry_module':m['entry'],'context_module':m['context'],'independent_leaf_modules':len(m['modules']),'signed_binary_joins':count,'source_leaf_proofs':len(declared),'endpoint_leaf_proofs':len(arity),'contradictions':empty,'arity_checked_policies':policies,'min_leaf_arity':min(arity,default=0),'max_leaf_arity':max(arity,default=0),'monolithic_sha256':m['original_sha256'],'file_hashes_checked':len(m['file_sha256']),'kernel_checked':False}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('modules',type=Path);a=p.parse_args();print(json.dumps(audit(a.modules),indent=2))
