"""Read back the published 11 source files independently of the split generator."""
import argparse
from hashlib import sha256
from itertools import combinations, product
import gzip
import json
from pathlib import Path
import re
import subprocess
import tempfile

TARGET = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4'
TRIPLES = ((1,2,3), (12,13,14), (13,14,15))
OLD_UNITS = [((6,7,8),True), ((7,8,9),False), ((6,7,9),True), ((6,8,9),True),
             ((3,4,5),False), ((10,11,12),False), ((7,9,10),False)]
ROOT = Path(__file__).resolve().parent
PROBLEM = TARGET.rsplit('.',1)[0]


def condition(t, b):
    return '  g %d %d %d = %s →\n' % (*t,str(b).lower())


def extract(source, j):
    body=re.search(rf'^def H{j} : Prop :=\n(.+?)(?=\n\n(?:def H\d+ : Prop|theorem main :))',source,re.M|re.S)
    if not body: raise ValueError(f'missing H{j} body')
    return body.group(1).strip()


def decode(source, key):
    raw={name:[int(x,0) for x in vals.split(',')]
         for name,vals in re.findall(rf'^def ({key}[AB0-9]+) : Array Nat := #\[(.*)\]$',source,re.M)}
    text=source.split(f'def {key}Decode ',1)[1].split(f'def {key}List',1)[0]
    args=re.search(r'if x % 2 = 0 then \(\(p >>> \((\d+) \* \(\(x >>> 1\) % (\d+)\)\)\) % (\d+)\)',text)
    if not args:raise ValueError(f'wrong low decoder for {key}')
    width,lcap,cap=map(int,args.groups())
    upper=re.search(r'else if x % 4 = 1 then \(\(q >>> \(\d+ \* \(\(x >>> 2\) % (\d+)\)\)\) % \d+\)',text)
    hcap=int(upper.group(1))
    step=[int(x) for x in re.findall(rf'{key}Decode p q n \(x >>> (\d+)\)',text)]
    block,limit=map(int,re.search(rf'def {key}List .*?{key}A.getD \(i / (\d+)\).*?\) (\d+) \({key}Read i\)',source).groups())
    pages=sorted((int(k.removeprefix(key)),v) for k,v in raw.items() if k.removeprefix(key).isdigit())
    if [i for i,_ in pages]!=list(range(len(pages))): raise ValueError('table pages')
    rows=[]
    for _,words in pages:
        for word in words:
            j=len(rows);row=[]
            while word>1:
                if word%2==0:
                    row.append((raw[key+'A'][j//block]>>(width*((word>>1)%lcap)))%cap);word>>=step[0]
                elif word%4==1:
                    row.append((raw[key+'B'][j//block]>>(width*((word>>2)%hcap)))%cap);word>>=step[1]
                else:row.append((word>>2)%cap);word>>=step[2]
            if word!=1 or len(row)>limit: raise ValueError(('sentinel/fuel',key,j))
            rows.append(row)
    return rows


def audit(checker,original,manifest,parent):
    base=extract(parent.read_text(),4)
    outcome='  joined 4 4 ∨ joined 5 3'
    if not base.endswith(outcome):raise ValueError('canonical H4 changed')
    result=[]; geometries=[]; canonical_input=original.read_text().splitlines()
    if canonical_input[0]!='p cnf 1040 35751':raise ValueError('expected H4 base')
    original_rows=[tuple(map(int,l.split()[:-1])) for l in canonical_input[1:]]
    variables=list(combinations(range(16),3))
    triples={t:i for i,t in enumerate(variables,1)}
    codes={256*a+16*b+c:i for i,(a,b,c) in enumerate(variables,1)}
    for k in range(1,5):
        for a,b in combinations(range(16),2): codes[4096+256*k+16*a+b]=len(codes)+1
    stages=[(TARGET+'.R1',list(product([False,True],repeat=1))),*((
             TARGET+f'.R1.H{side+1}.R1',[(bool(side),*pair) for pair in product([False,True],repeat=2)])
             for side in range(2))]
    for rid,stories in stages:
        source=(ROOT/'ready/reductions'/(rid+'.lean')).read_text()
        for k,bits in enumerate(stories,1):
            addition=''.join(condition(t,b) for t,b in zip(TRIPLES,bits))
            assert extract(source,k) == base.replace(outcome,addition+outcome)
        result.append([rid,len(stories)])
    for z,bits in enumerate(product([False,True],repeat=3)):
        s=z//4+1;t=z%4+1
        rid=TARGET+f'.R1.H{s}.R1'; leaf=rid+f'.H{t}'
        path=ROOT/'ready/proofs'/(leaf+'.lean'); source=path.read_text(); data=path.read_bytes()
        md=manifest['proofs'][z]['finite_replay']
        assert md['lean_sha256']==sha256(data).hexdigest()
        assert md['extra_orientations']==[[list(q),v] for q,v in zip(TRIPLES,bits)]
        ns='R_'+rid.replace('.','_')
        assert source.splitlines()[0]=='import OMAReductions.'+ns
        assert source.count('theorem OMA.solution : OMA.'+ns+f'.H{t} := by')==1
        unit_list=re.search(r'^def units : List W40Rules.Unit := (\[.*?\])',source,re.M|re.S).group(1)
        actual=[((int(a),int(b),int(c)),v=='true') for a,b,c,v in re.findall(r'\(\((\d+),(\d+),(\d+)\),(true|false)\)',unit_list)]
        assert actual==OLD_UNITS+list(zip(TRIPLES,bits))
        physical=[int(x,0) for x in re.search(r'^def physical : Array Nat := #\[(.+)\]$',source,re.M).group(1).split(',')]
        lit=decode(source,'lit');refs=decode(source,'reason'); n=len(lit)-len(refs)
        assert n==md['replay_counts']['source_clauses'] and len(refs)==md['replay_counts']['learned_clauses']
        geom=original_rows+[(triples[q]*(1 if v else -1),) for q,v in zip(TRIPLES,bits)]
        input_ids={frozenset(row):i for i,row in enumerate(geom,1)}
        full=[[codes[physical[l//2]]*(1 if l%2 else -1) for l in row] for row in lit]
        renumber=[input_ids[frozenset(row)] for row in full[:n]]+list(range(len(geom)+1,len(geom)+len(refs)+1))
        assert len(set(renumber[:n]))==n
        cnf=('p cnf 1040 35754\n'+'\n'.join(' '.join(map(str,row))+' 0' for row in geom)+'\n').encode()
        assert sha256(cnf).hexdigest()==md['cnf_sha256']
        assert full[-1]==[] and all(h<j for j,rs in enumerate(refs,n) for h in rs)
        trace=''.join(' '.join(map(str,[renumber[j],*full[j],0,*(renumber[h] for h in rs),0]))+'\n' for j,rs in enumerate(refs,n)).encode()
        with tempfile.TemporaryDirectory(dir=ROOT/'build') as tmp:
            f=Path(tmp)/'case.cnf';f.write_bytes(cnf)
            proc=subprocess.run([checker,str(f)],input=trace,capture_output=True)
        if proc.returncode or b'c VERIFIED' not in proc.stdout:raise ValueError((leaf,proc.stdout))
        geometries.append({'id':leaf,'signs':bits,'bytes':len(data),'lean_sha256':sha256(data).hexdigest(),
            'concrete_lrathints':sum(map(len,refs)),'learned':len(refs),'initial':n,'sha256_regenerated_lrat':sha256(trace).hexdigest(),
            'checker_exit':proc.returncode,'checker_stdout':proc.stdout.decode()})
    return {'canonical_parent':'reductions/'+parent.name,'canonical_parent_sha256':sha256(parent.read_bytes()).hexdigest(),'binary_and_four_way_reductions':result,'eight_exact_leaves':geometries}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('checker');p.add_argument('original',type=Path);p.add_argument('out',type=Path);p.add_argument('--parent',type=Path,required=True);a=p.parse_args()
    receipt=audit(a.checker,a.original,json.loads((ROOT/'ready/manifest.json').read_text()),a.parent)
    a.out.write_text(json.dumps(receipt,indent=2)+'\n')
    print('Verified',len(receipt['binary_and_four_way_reductions']),'exhaustive reductions and',len(receipt['eight_exact_leaves']),'Lean-encoded positive LRAT certificates.')
