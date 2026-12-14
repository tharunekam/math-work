"""Independent Fraction replay of a conditional q-leaf/frontier packet.

Uses immutable original graph, capacity dual, and witness-energy expansion.
Adds only ordinary integer squares to the original degree-two verifier.
No optimization libraries and no trust in floating-point bounds. Never
asserts complete D2 coverage, Lean acceptance, or the registered theorem.
Session sess-20261214-0605-46fb.
"""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import argparse,json,runpy,sys

HERE=Path(__file__).resolve().parent
SESSION=HERE.parents[1]
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('packet',type=Path)
cli.add_argument('--report',type=Path,required=True)
args=cli.parse_args()


def require(condition,message):
    if not condition:raise ValueError(message)


raw=args.packet.read_bytes();packet=json.loads(raw)
require(packet.get('scope')=='conditional_frontier','conditional scope missing')
require(packet.get('status')=='exact_conditional_subtree','not an exact subtree packet')
require('tree' in packet,'missing tree')
manifest=json.loads((SESSION/'inputs/manifest.json').read_text())
original=SESSION/'inputs/verify_rlt.py'
original_sha=next(x['sha256'] for x in manifest['files'] if x['local_name']=='verify_rlt.py')
require(sha256(original.read_bytes()).hexdigest()==original_sha,'original verifier changed')
sys.argv=[str(original),'--certificate',str(args.packet),'--mask','24575',
          '--heavy','0,1,2,3,4,5,6,7','--alpha','2/5','--order','0,5']
sys.path.insert(0,str(original.parent))
v=runpy.run_path(str(original),run_name='immutable_original_verifier')
domain={'vertices':list(v['LABELS']),'edges':sorted(map(list,v['EDGES'])),
        'heavy':list(range(8)),'alpha':'2/5','orientation':[[0,5]]}
require(packet['domain']==domain,'exact D2 domain mismatch')
require(packet['alpha']=='2/5' and packet['orientation']==[[0,5]],'header domain mismatch')
keys=['domain','sources','seed_path','seed_input_sha256','adaptive_rule','split_mode','scope']
context={k:packet[k] for k in keys}
require(sha256(json.dumps(context,sort_keys=True,separators=(',',':')).encode()).hexdigest()==packet['binding'],
        'packet binding mismatch')
for filename,expected in packet['sources'].items():
    require(sha256(Path(filename).read_bytes()).hexdigest()==expected,'source hash mismatch: '+filename)
seed_raw=Path(packet['seed_source']).read_bytes();seed=json.loads(seed_raw)
require(sha256(seed_raw).hexdigest()==packet['seed_input_sha256'],'seed input hash mismatch')
require(seed['domain']==domain,'seed domain mismatch')
N=v['N'];identity=v['IDENTITY']


def path_value(path):
    require(isinstance(path,list),'path list')
    out=[]
    for a,b in path:
        require(len(a)==N and all(type(x) is int for x in a),'path normal')
        require(type(b) is str,'exact threshold string')
        out.append((tuple(a),F(b)))
    return out


seed_path=path_value(packet['seed_path'])
require(seed_path==path_value(seed['path']),'seed signed path mismatch')
rows=[]
for mask in range(1<<N):
    a=v['mask_row'](mask)
    if v['ind'](a) and all(a[i] or not v['ind'](v['add'](a,identity[i])) for i in range(N)):
        rows.append((tuple(-x for x in a),-F(2,5)))
rows.append((tuple(int(i in range(8)) for i in v['LABELS']),F(1,2)))
rows.append((tuple(int(i==0)-int(i==5) for i in v['LABELS']),F(0)))
rows+=seed_path
stats=[]


def leaf(proof,path):
    require(isinstance(proof,list) and len(proof)==3,'q-leaf arity')
    terms,halves,squares=proof
    normals=list(identity)+[tuple(F(x)-b for x in a) for a,b in rows]
    remain=[F(x,25) for x in v['product'](v['ONES'],v['ONES'])]
    for i,j,weight in terms:
        q=F(weight)
        require(type(i) is int and type(j) is int and 0<=i<=j<len(normals) and q>=0,'invalid product')
        remain=[x-q*y for x,y in zip(remain,v['product'](normals[i],normals[j]))]
    for a,weight in squares:
        q=F(weight)
        require(len(a)==N and all(type(x) is int for x in a) and q>=0,'invalid integer square')
        remain=[x-q*y for x,y in zip(remain,v['product'](a,a))]
    total=F(0)
    for mask,p,weight,lower,upper in halves:
        q=F(weight)
        require(type(mask) is int and type(p) is int and q>0 and 0<=mask<(1<<N) and 0<=p<N and not(mask>>p&1),
                'invalid feasible half')
        a=v['mask_row'](mask)
        require(v['derive'](rows,tuple(-x for x in a),lower)>=-F(1,2),'negative pivot mass')
        require(v['derive'](rows,v['add'](a,identity[p]),upper)>=F(1,2),'pivot exceeds capacity')
        remain=[x-q*y for x,y in zip(remain,v['witness_energy'](mask,p))]
        total+=q
    require(total==1,'mixture mass differs from1')
    require(all(x>=0 for x in remain),'negative coefficient residual')
    stats.append({'relative_path':path,'products':len(terms),'squares':len(squares),
                  'halves':len(halves),'positive_residuals':sum(x>0 for x in remain)})


def visit(node,path):
    require(isinstance(node,list) and len(node)>0,'tree node')
    if node[0]=='q':
        require(len(node)==2,'q node arity');leaf(node[1],path)
    elif node[0]=='b':
        require(len(node)==5,'branch arity')
        _,normal,threshold,left,right=node
        require(len(normal)==N and all(type(x) is int for x in normal),'branch normal')
        require(type(threshold) is str,'branch exact threshold')
        b=F(threshold);a=tuple(normal)
        rows.append((a,b));visit(left,path+'0')
        rows[-1]=(tuple(-x for x in a),-b);visit(right,path+'1');rows.pop()
    else:raise ValueError('unknown tree constructor')


visit(packet['tree'],'')
report={'session_id':'sess-20261214-0605-46fb','packet_sha256':sha256(raw).hexdigest(),
        'auditor_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
        'original_verifier_sha256':original_sha,'domain':domain,
        'seed_path':packet['seed_path'],'binding':packet['binding'],
        'leaves':stats,'coverage_complete_within_seed':True,
        'complete_D2_proof':False,'lean_acceptance':False,
        'scope':'Exact rational conditional subtree only; seed and orientation remain premises.'}
args.report.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['packet_sha256','leaves','coverage_complete_within_seed',
                                      'complete_D2_proof','lean_acceptance']}),flush=True)
