"""Assemble the independent five original C00 cones using one explicit total-mass split.

The extra nonnegative branch contains all normalized weights. Its negative branch
has an exact negative-total contradiction. The added row lets all five cone
packets retain their all-ones product generator through an index permutation.
"""
import argparse
from collections import Counter
import hashlib
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PUBLISHED=(HERE/'compile_hosted_cell.py').is_file()
COMPUTE=HERE if PUBLISHED else HERE.parent/'vega113-compute'
BRIDGE=HERE.parent/'bridge' if PUBLISHED else HERE/'bridge'
sys.path.insert(0,str(COMPUTE))
import compile_hosted_cell as wire

SOURCES=Path(os.environ.get('W113_C00_CONES',HERE/'endpoint-cone-results/C00' if PUBLISHED else HERE/'hybrid/C00'))
OUT=Path(os.environ.get('W113_C00_OUTPUT',HERE/'original-c00-normalized' if PUBLISHED else SOURCES/'normalized-originals'))
BASE=list(map(tuple,wire.getbase(0)))
TOTAL=(1,)*13
SYNTHETIC_SPLITS=[{'path':'','form':list(TOTAL),'kind':'total_mass','physical':False,
    'live_child':'1','vacuous_child':'0','before_split_row_count':len(BASE),
    'negative_total_dual':[[len(BASE),'1']],'derived_from':'sum(x) = 1',
    'original_geometry_root':'1','physical_path_rule':'remove leading 1'}]
OLD_SOURCE=HERE/'c00-original-prior.json' if PUBLISHED else next(COMPUTE.glob('vega13-*/cells/00/source.json'))
OLD_SHA=wire.digest(OLD_SOURCE)
OLD=json.loads(OLD_SOURCE.read_bytes())
NODES={n['id']:n for n in OLD['nodes']}
def compact(v):return json.dumps(v,separators=(',',':'))
def widen(R,v):return R if v in R[38:] else R+[v]
def topology():
    leaves={};branches={'':{'kind':'split','form':list(TOTAL)},'0':{'kind':'empty','dual':[[len(BASE),'1']]}}
    seen=set()
    def visit(i,p,before,after):
        assert i not in seen;seen.add(i);n=NODES[i]
        if n['kind']!='split':
            leaves[i]=(p,before,after);return
        v=tuple(n['coefficients']);branches[p]={'kind':'split','form':list(v)}
        for k,b,sg in [('nonnegative','1',1),('negative','0',-1)]:
            r=tuple(x*sg for x in v);visit(n[k],p+b,widen(before,r),after+[r])
    visit(0,'1',BASE,BASE+[TOTAL])
    assert seen==set(NODES) and set(leaves)=={3,4,2787,2833,2834}
    assert len(branches)==6 and len(leaves)==5
    return leaves,branches

def project(i):
    leaves,_=topology();p,old,outer=leaves[i];old=list(old)+[TOTAL]
    f=SOURCES/f'node{i}.json';tmp_input=None
    if not f.is_file():
        stored=f.with_suffix('.json.xz')
        assert stored.is_file(),f'missing original source {stored}'
        tmp_input=TemporaryDirectory(dir=os.environ.get('W113_C00_TEMP','/tmp'))
        f=Path(tmp_input.name)/f.name
        with lzma.open(stored,'rb') as src,f.open('wb') as dst:shutil.copyfileobj(src,dst)
    idx=wire.IndexedNodes(f);meta=idx.metadata
    assert meta['cell']==0 and meta['node']==i and meta['prior_sha256']==OLD_SHA
    assert not meta['pending'] and list(map(tuple,meta['base']))==old
    baseMap=[outer.index(v) for v in old]
    assert all(old[j]==outer[q] for j,q in enumerate(baseMap))
    fhash=wire.digest(f);OUT.mkdir(exist_ok=True)
    dest=OUT/f'node{i}.jsonl.xz';receipt=OUT/f'node{i}-receipt.json'
    if dest.exists() and receipt.exists():
        prior=json.loads(receipt.read_bytes())
        if prior['raw_sha256']==fhash and prior['normalized_sha256']==wire.digest(dest):idx.close();return prior
    tmp=dest.with_suffix('.tmp');stats=Counter();seen=set()
    def remap(terms,m):return [[m[j],q] for j,q in terms]
    with lzma.open(tmp,'wt',preset=2,encoding='ascii') as stream:
        def walk(path,rows,m):
            assert path not in seen;seen.add(path);n=idx[path];k=n['kind'];stats[k]+=1
            if k=='split':
                v=wire.form(n);assert len(v)==13
                out={'kind':'split','form':list(v)}
            elif k=='empty':
                d=wire.checked_projection(n['dual'],m,rows,[-1]*13);out={'kind':'empty','dual':d}
            else:
                assert k=='endpoint_mixture'
                # Prove the capacity rows and all 91 energy coefficients in the new context.
                wire.aff(n,tuple(rows),tuple(m));stats['policies']+=len(n['policies'])
                pol=[[mask,j,q,remap(lo,m),remap(hi,m)] for mask,j,q,lo,hi in n['policies']]
                terms=[]
                for t in n['terms']:
                    if isinstance(t[0],str):
                        assert t[0] in ('square','density');terms.append(t);continue
                    a,b=sorted((m[t[0]],m[t[1]]));terms.append([a,b,t[2]])
                out={'kind':k,'policies':pol,'terms':terms}
            stream.write(compact([p+path,out])+'\n')
            if k=='split':
                for b,sg in [('0',-1),('1',1)]:
                    v1=tuple(sg*x for x in v);walk(path+b,rows+[v1],m+[len(rows)])
        walk('',outer,baseMap)
    assert seen==set(idx.offsets);idx.close();tmp.replace(dest)
    result={'cell':0,'original_node':i,'prefix':p,'guard':'all-ones nonnegative',
            'prior_sha256':OLD_SHA,'raw_sha256':fhash,'normalized_sha256':wire.digest(dest),
            'verified':dict(stats),'quadratic_identities':91*stats['endpoint_mixture'],
            'capacity_decompositions':2*stats['policies'],'records':len(seen)}
    receipt.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);return result

def final(dest,work):
    sources,branches=topology();rows={i:project(i) for i in sources}
    dest.mkdir(parents=True,exist_ok=True);work.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(dir=work,prefix='w113-c00-original-') as staging:
        p=Path(staging)/'packet.json';stats=Counter();synthetic=[]
        with p.open('w') as out:
            out.write('{"cell":0,"base":'+compact(BASE)+',"pending":[],"nodes":{')
            first=True
            def record(path,node):
                nonlocal first
                if node['kind']=='split' and len(set(node['form']))==1:
                    if not path:
                        assert node['form']==list(TOTAL);synthetic.extend(SYNTHETIC_SPLITS)
                    else:
                        k=node['form'][0];bit='1' if k>=0 else '0'
                        synthetic.append({'path':path,'form':node['form'],'physical':False,'derived_from':'sum(x) = 1','value_on_simplex':k,'live_child':bit,'vacuous_child':'0' if bit=='1' else '1'})
                if not first:out.write(',')
                first=False;out.write(compact(path)+':'+compact(node))
            for k,n in branches.items():record(k,n)
            for i in rows:
                with lzma.open(OUT/f'node{i}.jsonl.xz','rt') as parts:
                    for line in parts:
                        k,n=json.loads(line);record(k,n)
                stats.update(rows[i]['verified'])
            out.write('},"synthetic_splits":'+compact(synthetic)+'}\n')
        receipt={'whole_cell':True,'open_leaves':0,'cell':0,'packet_sha256':wire.digest(p),
                 'closed_leaves':stats['endpoint_mixture']+stats['empty']+1,'exact_endpoint_policies':stats['policies'],
                 'originals':rows,'original_w22_sha256':OLD_SHA,'synthetic_splits':synthetic}
        if merged_path:=os.environ.get('W113_C00_MERGED_PACKET_XZ'):
            merged=Path(merged_path);merged.parent.mkdir(parents=True,exist_ok=True)
            temp=merged.with_suffix(merged.suffix+'.tmp')
            with p.open('rb') as src,lzma.open(temp,'wb',preset=3) as sink:
                shutil.copyfileobj(src,sink,1024*1024)
            temp.replace(merged)
            receipt['normalized_packet_xz']={'name':merged.name,'sha256':wire.digest(merged),'bytes':merged.stat().st_size,
                'uncompressed_sha256':receipt['packet_sha256']}
        (dest/'five-source-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
        # The registered compiler replays the closed tree again and emits the actual proof.
        bound=Path(staging)/'lowered';bound.mkdir()
        subprocess.run([sys.executable,'-S',str(COMPUTE/'compile_hosted_cell.py'),str(p),str(bound),'--compress-canonical','--mapped-input'],check=True)
        report=json.loads((bound/'H1Cell00-compilation-receipt.json').read_bytes())
        assert report['exact']['endpoint_mixture']==stats['endpoint_mixture'] and report['exact']['policies']==stats['policies']
        assert report['exact']['empty']==stats['empty']+1
        monolith=bound/'H1Cell00.lean'
        subprocess.run([sys.executable,'-S',str(COMPUTE/'stream_split_emitted.py'),str(monolith),str(Path(staging)/'modules'),'--prefix','H1C00','--entry','H1Cell00','--leaves','24','--bytes','120000'],check=True)
        audit=subprocess.check_output([sys.executable,'-S',str(BRIDGE/'verify_emitted.py'),str(Path(staging)/'modules')])
        (dest/'literal-replay.json').write_bytes(audit)
        for path in [bound/'H1Cell00-compilation-receipt.json',bound/'H1Cell00-canonical.json.xz',Path(staging)/'modules.tar.xz']:
            shutil.copyfile(path,dest/path.name)
        print('whole original archive',wire.digest(dest/'modules.tar.xz'),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('slots',nargs='*',type=int);ap.add_argument('--final',type=Path);ap.add_argument('--work',type=Path,default=Path('/dev/shm'))
    args=ap.parse_args()
    if args.final:final(args.final,args.work)
    else:
        for slot in args.slots:project(slot)
