"""Continue one explicitly signed D2 frontier with a separate exact cache.

All output is CONDITIONAL ON seed_path, never a complete D2 certificate by
itself. Every cache record binds the domain, all generator sources, rule,
seed input hash, and exact ordered seed_path. Existing root caches are read
only for the explicit seed; they are never resumed as this runner's cache.
Session sess-20261214-0605-46fb.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import sys
import time
import traceback
from fractions import Fraction as F

HERE=Path(__file__).resolve().parent
SEARCH=HERE.parents[1]/'search'
cli=argparse.ArgumentParser(add_help=False)
cli.add_argument('--seed-node',type=Path,required=True)
cli.add_argument('--probe-only',action='store_true')
cli.add_argument('--resume-dir',type=Path,action='append',default=[])
cli.add_argument('--max-depth',type=int,default=40)
cli.add_argument('--split-mode',choices=['capacity-first','dual-capacity'],default='capacity-first')
own,rest=cli.parse_known_args()
sys.argv=[sys.argv[0]]+rest
sys.path.insert(0,str(SEARCH/'sos'))
import adaptive_squares as adaptive
s=adaptive.s;r,c,np=s.r,s.c,s.np
n,args=c.n,c.args


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def signed_path(value):
    if not isinstance(value,list):raise ValueError('path must be a list')
    out=[]
    for item in value:
        if not isinstance(item,list) or len(item)!=2:raise ValueError('path entry')
        a,b=item
        if len(a)!=n or any(type(v) is not int for v in a):raise ValueError('path normal')
        if type(b) is not str:raise ValueError('path threshold must be exact text')
        out.append([a,str(F(b))])
    return out


def main():
    if not 1<=own.max_depth<=128:raise ValueError('depth limit')
    # Prevent the caller from directing even this isolated runner into live cache.
    output=args.output.resolve()
    if not output.is_relative_to(HERE):raise ValueError('output must stay in solver-review')
    outdir=output.parent/(output.stem+'-nodes')
    output.parent.mkdir(parents=True,exist_ok=True);outdir.mkdir(parents=True,exist_ok=True)
    raw=own.seed_node.read_bytes();seed=json.loads(raw)
    seed_path=signed_path(seed['path'])
    domain={'vertices':list(c.engine['V']),
            'edges':sorted([list(p) for p in c.engine['edges']
                            if p[0] in c.engine['V'] and p[1] in c.engine['V']]),
            'heavy':sorted(c.engine['heavy']),'alpha':str(args.alpha),
            'orientation':[list(o) for o in c.engine['orders']]}
    if seed.get('domain')!=domain:raise ValueError('seed graph/domain mismatch')
    sources={str(p.resolve()):digest(p) for p in [Path(__file__),HERE/'adaptive_squares.py',
             SEARCH/'sos/recursive_sos.py',SEARCH/'sos/recursive_complete.py',
             SEARCH/'sos/complete_candidates.py',c.INPUTS/'rlt_search.py',c.INPUTS/'verify.py']}
    context={'domain':domain,'sources':sources,'seed_path':seed_path,
             'seed_input_sha256':hashlib.sha256(raw).hexdigest(),
             'adaptive_rule':adaptive.RULE,'split_mode':own.split_mode,
             'scope':'conditional_frontier'}
    binding=hashlib.sha256(json.dumps(context,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    common=dict(context,binding=binding,session_id='sess-20261214-0605-46fb',
                seed_source=str(own.seed_node.resolve()),seed_original_binding=seed.get('binding'))
    cache={}
    for directory in own.resume_dir:
        directory=directory.resolve()
        if not directory.is_relative_to(HERE):raise ValueError('resume cache must stay in solver-review')
        for filename in directory.glob('*.json'):
            record=json.loads(filename.read_text())
            if any(record.get(k)!=v for k,v in common.items()):
                raise ValueError('conditional cache binding mismatch: '+str(filename))
            full=signed_path(record['path'])
            if full[:len(seed_path)]!=seed_path:raise ValueError('cache lost seed prefix')
            cache[tuple((tuple(a),b) for a,b in full)]=record
    e=c.Engine(args.alpha);eye=np.eye(n,dtype=int)
    for u,v in c.engine['orders']:
        e.add(eye[c.engine['V'].index(u)]-eye[c.engine['V'].index(v)],F(0))
    for a,b in seed_path:e.add(np.asarray(a,dtype=int),F(b))
    path=seed_path.copy();start=time.perf_counter()
    stats={'nodes':0,'leaves':0,'max_relative_depth':0,'extended_nodes':0,'square_splits':0}

    def record_base(depth):
        return dict(common,node=stats['nodes'],relative_depth=depth,
                    path=path.copy(),relative_path=path[len(seed_path):].copy())

    def split_for(project,xs,lo,hi):
        split=None
        if project is not None:
            Y=np.zeros((n,n));ii,jj=np.triu_indices(n)
            Y[ii,jj]=project[3].x[:-1];Y[jj,ii]=Y[ii,jj]
            if own.split_mode=='dual-capacity':split=r.priced_capacity_split(e,Y,project[0])
            if split is None:
                mean=Y.sum(axis=1);vals=c.B*mean;adj=vals@c.A;rem=.5-vals.sum(axis=1)
                en=np.where((rem[:,None]>-1e-7)&(rem[:,None]<mean[None,:]+1e-7)&(c.B==0),
                            (vals*adj).sum(axis=1)[:,None]+2*rem[:,None]*adj,np.inf)
                for k in np.argsort(en,axis=None)[:40]:
                    mask,p=np.unravel_index(k,en.shape)
                    for a in (c.B[mask],c.B[mask]+eye[p]):
                        low,high=e.opt(a)[0],-e.opt(-a)[0]
                        if low<.5-1e-5 and high>.5+1e-5 and min(.5-low,high-.5)>.08*(high-low):
                            split=(a,F(1,2));break
                    if split is not None:break
            if split is None:
                for a,b in r.negative_cuts(Y):
                    low,high=e.opt(a)[0],-e.opt(-a)[0]
                    if low < -1e-5 and high>1e-5 and min(-low,high)>.08*(high-low):
                        split=(a,b);stats['square_splits']+=1;break
        else:
            sums=c.B@xs.T;cm=1-c.B
            cutloss=((c.B@c.A)*c.B).sum(axis=1)+((cm@c.A)*cm).sum(axis=1)
            possible=(sums.min(axis=1)<.5-1e-6)&(sums.max(axis=1)>.5+1e-6)&(c.B[:,0]==0)
            rank=np.flatnonzero(possible)
            if len(rank):
                fraction=np.mean(sums[rank]>.5,axis=1)
                score=cutloss[rank]+3*np.abs(fraction-.5)+8*np.abs(sums[rank].mean(axis=1)-.5)
                split=(c.B[rank[np.argmin(score)]],F(1,2))
        if split is None:
            lower=np.asarray([z[0] for z in lo]);upper=-np.asarray([z[0] for z in hi])
            k=int(np.argmax(upper-lower));split=(eye[k],c.engine['frac']((upper[k]+lower[k])/2))
        return split

    def rec(depth):
        stats['nodes']+=1;stats['max_relative_depth']=max(stats['max_relative_depth'],depth)
        if stats['nodes']>args.node_limit or depth>own.max_depth:raise RuntimeError('bounded_search_limit')
        node=stats['nodes'];record=record_base(depth)
        previous=cache.get(tuple((tuple(a),b) for a,b in path))
        if previous is not None:
            if 'tree' in previous:
                stats['leaves']+=1;return previous['tree']
            a,b=previous['split'];split=(np.asarray(a,dtype=int),F(b))
        else:
            lo=[e.opt(row) for row in eye];hi=[e.opt(-row) for row in eye]
            if any(z is None for z in lo+hi):raise RuntimeError('infeasible_cell_requires_exact_certificate')
            xs=np.asarray([z[1] for z in lo+hi]);adaptive.adaptive_rlt.last=None
            project=adaptive.adaptive_rlt(e,xs)
            record.update(bound=None if project is None else float(project[0]),
                          separation=adaptive.adaptive_rlt.last)
            if adaptive.adaptive_rlt.last and adaptive.adaptive_rlt.last['extended']:stats['extended_nodes']+=1
            cert=s.exact_sos(e,project) if project is not None and project[0]<.040000003 else None
            if cert is not None:
                record['tree']=['q',cert];stats['leaves']+=1
                (outdir/f'leaf-{node:05d}.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
                print(json.dumps(dict(stats,event='exact_conditional_leaf',bound=project[0],elapsed=time.perf_counter()-start)),flush=True)
                return record['tree']
            if project is not None:
                Y=np.zeros((n,n));ii,jj=np.triu_indices(n)
                Y[ii,jj]=project[3].x[:-1];Y[jj,ii]=Y[ii,jj];record['moment']=Y.tolist()
            split=split_for(project,xs,lo,hi);a,b=split
            record['split']=[list(map(int,a)),str(b)]
            (outdir/f'node-{node:05d}.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
            print(json.dumps(dict(stats,event='conditional_split',bound=record['bound'],
                                  normal=list(map(int,a)),threshold=str(b),elapsed=time.perf_counter()-start)),flush=True)
        if own.probe_only:return None
        a,b=split;children=[]
        for sign in (1,-1):
            e.add(sign*a,sign*b);path.append([list(map(int,sign*a)),str(sign*b)])
            children.append(rec(depth+1));path.pop();e.pop()
        return ['b',list(map(int,a)),str(b),*children]

    try:
        tree=rec(0)
        result=dict(common,stats=stats,status='exact_conditional_subtree' if tree is not None else 'open_conditional_probe',
                    elapsed=time.perf_counter()-start,alpha=str(args.alpha),orientation=domain['orientation'])
        if tree is not None:result['tree']=tree
        output.write_text(json.dumps(result,separators=(',',':'))+'\n')
        print(json.dumps({k:v for k,v in result.items() if k in ('stats','status','elapsed','binding')}),flush=True)
        return 0 if tree is not None else 2
    except Exception as exc:
        traceback.print_exc()
        result=dict(common,stats=stats,status='incomplete_conditional_frontier',error=str(exc),elapsed=time.perf_counter()-start,
                    stopped_path=path.copy())
        output.with_name(output.stem+'-summary.json').write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps({k:v for k,v in result.items() if k in ('stats','status','error','elapsed','binding')}),flush=True)
        return 2


if __name__=='__main__':raise SystemExit(main())
