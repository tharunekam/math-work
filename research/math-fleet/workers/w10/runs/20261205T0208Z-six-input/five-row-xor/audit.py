"""A separate coefficient-triple enumeration plus direct arbitrary-precision product checks."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys

folder=Path(__file__).resolve().parent
spec=json.loads((folder/'input.json').read_text());original=folder.parent/'published/table.json'
assert sha256(original.read_bytes()).hexdigest()==spec['published_table_sha256']
published=json.loads(original.read_text())
binary=Path(sys.argv[1]).resolve();small=96
all_found=[];control=[]
with TemporaryDirectory() as temporary:
    for i,(src,group) in enumerate(zip(published,spec['rows'],strict=True)):
        marks=[e[0] for e in src['marks']]
        assert marks==group['marks'] and group['abc']==src['abc']
        extra=sorted((set(b-a for a,b in zip(marks,marks[1:]))|set(gcd(a,b) for a,b in zip(marks,marks[1:])))-set(marks))
        assert extra==group['additional']
        for x,y in src['marks']:
            assert y*y==prod(1+k*x for k in src['abc'])
        # Exhaust all triples, without factoring, modular characters, or the pivot theorem.
        good=[]
        for a in range(1,small-1):
            for b in range(a+1,small):
                pair=(1+a*marks[0])*(1+b*marks[0])
                for c in range(b+1,small+1):
                    v=pair*(1+c*marks[0])
                    if isqrt(v)**2!=v:continue
                    if all(isqrt(w:=prod(1+k*x for k in (a,b,c)))**2==w for x in marks[1:4]):good.append([a,b,c])
        out=subprocess.check_output([str(binary)],input=' '.join(map(str,[small,*marks[:4]]))+'\n',text=True,stderr=subprocess.DEVNULL)
        given=[]
        for line in out.splitlines():
            abc=list(map(int,line.split()))
            if all(isqrt(w:=prod(1+k*x for k in abc))**2==w for x in marks[:4]):given.append(abc)
        assert sorted(good)==sorted(given) and len(given)==len(set(map(tuple,given)))
        control.append({'i':i,'triples':small*(small-1)*(small-2)//6,'all_four':good})
        if (folder/'results'/f'row-{i:02}.json').exists():
            full=json.loads((folder/'results'/f'row-{i:02}.json').read_text())
            assert full['status']=='completed' and full['bound']==spec['upper'] and full['with_extra']
            assert full['index']==i and full['checked_smallest_four']==marks[:4]
            assert full['all_tested']==sorted(marks+extra)
            for n,dig in full['source_sha256'].items():assert sha256((folder/n).read_bytes()).hexdigest()==dig
            found=[]
            for m in full['models']:
                abc=m['abc'];assert abc==sorted(set(abc)) and len(abc)==3
                ylist=[]
                for x in sorted(marks+extra):
                    w=prod(1+k*x for k in abc);y=isqrt(w)
                    if y*y==w:ylist.append([x,y])
                assert ylist==m['roots'];found.append(abc)
            assert group['abc'] in found
            all_found.append(dict(i=i,models=found,all_original=found==[group['abc']],
                 histogram=dict(Counter(len(m['roots']) for m in full['models'])),fingerprints=full['metrics']['fingerprint_candidates'],
                 partner_joins=full['metrics']['partners'],seconds=full['elapsed_seconds']))
result=dict(small_bound=small,small_direct_triples=sum(z['triples'] for z in control),small_control=control,
   completed=len(all_found),source_five_squared=60,
   total_new_six=sum(sum(int(n) for k,n in z['histogram'].items() if int(k)>=6) for z in all_found),
   partner_joins=sum(z['partner_joins'] for z in all_found),fingerprint_candidates=sum(z['fingerprints'] for z in all_found),
   other_four_anchor_models=sum(sum(t!=spec['rows'][z['i']]['abc'] for t in z['models']) for z in all_found),
   cells=all_found)
# A repeated row deliberately stresses the equality buckets and unordered enumeration.
H=210
ref=subprocess.run([str(binary)],input=f'{H} 1 1 1 1'+chr(10),capture_output=True,text=True,check=True)
offered=[tuple(map(int,l.split())) for l in ref.stdout.splitlines()]
def one(t):
    a,b,c=t;v=(1+a)*(1+b)*(1+c);return isqrt(v)**2==v
correct={t for t in combinations(range(1,H+1),3) if one(t)}
assert len(offered)==len(set(offered)) and {t for t in offered if one(t)}==correct
col=json.loads((folder/'collision-control.json').read_text())
assert col['direct_squares']==len(correct) and col['fingerprint_rows']==len(offered)
result['synthetic_repeated_coordinate_control']=col
print(json.dumps(result,indent=2))
