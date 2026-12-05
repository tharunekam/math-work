"""Eliminate individual physical hosts when a required short direction forces a known nonzero defect."""
import argparse
from collections import Counter, deque
import ctypes
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys
import tempfile

sys.dont_write_bytecode = True


def need(ok, why):
    if not ok:
        raise ValueError(why)


def read(p):
    return json.loads(p.read_bytes())


def sha(p):
    return sha256(p.read_bytes()).hexdigest()


def to_hex(mask, n):
    return mask.to_bytes((n+7)//8,'little').hex()


def witness_chain(initial_shorts, positive_direction, edges):
    # Every marked point carries a proof that its defect must be zero on this
    # host. A breadth-first traversal yields a shortest contradictory chain.
    queue=deque(sorted(initial_shorts))
    parent={u:None for u in initial_shorts}
    while queue:
        v=queue.popleft()
        if v in positive_direction:
            path=[v]
            while parent[v] is not None:
                v=parent[v]
                path.append(v)
            return path[::-1]
        for w in edges.get(v,()):
            if w not in parent:
                parent[w]=v
                queue.append(w)
    return []


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('canonical','geometry','checker','direct','translated','unary-hosts','output'):
        p.add_argument('--'+key,required=True,type=Path)
    a=p.parse_args()
    control=runpy.run_path(str(Path(__file__).absolute().with_name('check-native-host-masks.py')))
    previous=read(a.unary_hosts)
    direct=read(a.direct)
    summary=read(a.translated)
    classes,provenance=control['translated_groups'](a.translated,direct,sha(a.direct))
    need(previous['sample']==323 and previous['class_census']==provenance and
         int(previous['signed_counts']['survives_all'])>0,'Wrong baseline unary-host receipt')
    need(summary['checker_sha256']==sha(a.checker)=='9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862',
         'Wrong canonical compiled checker')
    sys.path.insert(0,str(a.geometry.resolve()))
    import advance
    import verify_wide
    verify_wide.add=lru_cache(maxsize=65536)(verify_wide.add)
    verify_wide.sub=lru_cache(maxsize=65536)(verify_wide.sub)
    verify_wide.neg=lru_cache(maxsize=2187)(verify_wide.neg)
    verify_wide.line=lru_cache(maxsize=32768)(verify_wide.line)
    for op in ('add','sub','neg','line'):
        setattr(advance,op,getattr(verify_wide,op))
    base=verify_wide.source_table(a.canonical,323)
    driver=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'))
    model=driver['make_base'](323)
    neg=verify_wide.neg
    edges={}
    new_direction_evidence={}
    excluded=set(direct['excluded_short_directions'])|{1446}|set(summary['additional_forbidden_shorts'])
    excluded.update(int(v)for v in previous['checked_period_traces'])
    excluded.update(int(v)for v in previous['further_compiled_implications_to_period_obstructions'])
    so=ctypes.CDLL(str(a.checker.resolve()))
    ptr=ctypes.POINTER
    so.one_short_pass.argtypes=[ptr(ctypes.c_short),ptr(ctypes.c_short),ptr(ctypes.c_int),ptr(ctypes.c_longlong)]
    so.one_short_pass.restype=ctypes.c_int
    array=ctypes.c_short*2187
    for name in summary['interval_sha256']:
        for row in read(a.translated.with_name(name))['cases']:
            u=row['short_assumed']
            if u in excluded or not row['inferred_shorts']:
                continue
            need(row['outcome']=='SURVIVES_TRANSLATED_PLANE_SCREEN','Excluded source used as free implication')
            mapping=dict(base)
            mapping[u]=mapping[neg(u)]=0
            physical=array(*(mapping.get(i,-1)for i in range(2187)))
            verified=[]
            for wanted in row['rounds']:
                nxt=array()
                w=(ctypes.c_int*7)()
                stats=(ctypes.c_longlong*3)()
                outcome=so.one_short_pass(physical,nxt,w,stats)
                need(outcome==wanted['status']==0 and list(stats)==wanted['class_counts'],'Compiled implication changed')
                changes=[]
                for d in range(1,2187):
                    if physical[d]==nxt[d]:continue
                    need(physical[d]==-1 and nxt[d]==nxt[neg(d)]==0,'The embedded arrow is not mandatory shortness')
                    if d<neg(d):
                        changes.append(d)
                need(changes==wanted['new_native_directions'],'Different implication target')
                verified+=changes
                physical=nxt
            need(sorted(verified)==row['inferred_shorts'] and not excluded.intersection(verified),'Invalid unary survivor')
            edges[u]=sorted(verified)
            new_direction_evidence[u]={'interval':name,'rounds':row['rounds']}

    n_before=0
    n_removed=0
    count_by_length=Counter()
    used=Counter()
    orbits=[]
    with tempfile.TemporaryDirectory() as tmp:
        bf=Path(tmp)/'base.json'
        bf.write_text(json.dumps(model))
        g,opts=driver['options_after'](bf,[])
        for i in range(36):
            choices=sorted(opts[i],key=lambda z:(z[3],z[4]))
            old=previous['orbits'][i]
            bits=int.from_bytes(bytes.fromhex(old['mask_hex']['survives_all']),'little')
            need(len(choices)==old['unsigned_geometries'] and bits.bit_count()*4==old['signed_counts']['survives_all'],
                 'Incorrect per-orbit baseline')
            n_before+=bits.bit_count()*4
            killed=0
            witnesses=[]
            for j,(_,_,_,v,aidx) in enumerate(choices):
                if not(bits>>j)&1:continue
                host={'orbit':i,'vertex_a':g['PG'][aidx],'vertex_v':g['PG'][v],'signs':(0,0)}
                table=advance.direct_table(base,model['long_orbit_seeds'][i],host)
                shorts={d for d,t in table.items() if t==0 and d<neg(d)}
                if not any(d in edges for d in shorts):
                    continue
                positives={d for d,t in table.items() if t>0 and d<neg(d)}
                path=witness_chain(shorts,positives,edges)
                if not path:continue
                need(len(path)>1 and path[-1] in positives,'Trivial or invalid collision')
                # Store every signed physical value for the collision, and
                # verify that all edge sources and host endpoints apply there.
                signs=[]
                for sa,sv in ((0,0),(0,1),(1,0),(1,1)):
                    host['signs']=(sa,sv)
                    dmap=advance.direct_table(base,model['long_orbit_seeds'][i],host)
                    p0,p1=path[0],path[-1]
                    need(dmap[p0]==dmap[neg(p0)]==0 and dmap[p1]==dmap[neg(p1)]>0 and
                         all(y in edges[x]for x,y in zip(path,path[1:])),'Actual host does not contradict the implications')
                    signs.append(dmap[p1])
                witnesses.append({'unsigned_index':j,'pg_vertices':[v,aidx],'signed_ids_one_based':[4*j+t for t in (1,2,3,4)],
                                  'short_implication_chain':path,'actual_nonzero_sum_for_each_sign':signs})
                count_by_length[len(path)-1]+=4
                for x,y in zip(path,path[1:]):
                    used[x,y]+=4
                killed |= 1<<j
            n_removed+=killed.bit_count()*4
            live=bits^killed
            orbits.append({'orbit':i,'unsigned_geometries':len(choices),'baseline_signed_survivors':bits.bit_count()*4,
                           'new_signed_rejections':killed.bit_count()*4,'remaining_signed_hosts':live.bit_count()*4,
                           'new_incompatible_mask_hex':to_hex(killed,len(choices)),'remaining_hex':to_hex(live,len(choices)),
                           'physical_witnesses':witnesses})
    need(n_before==previous['signed_counts']['survives_all'],'Lost a baseline host')
    result={'sample':323,'canonical_source_commit':summary['source_commit'],'compiled_checker_sha256':sha(a.checker),
            'translated_census_sha256':sha(a.translated),'preceding_unary_host_census_sha256':sha(a.unary_hosts),
            'graph_edges':{str(k):v for k,v in edges.items()},'independently_recomputed_implication_sources':new_direction_evidence,
            'baseline_signed_survivors':n_before,'new_signed_rejections_from_nonzero_endpoints':n_removed,
            'remaining_signed_hosts':n_before-n_removed,'total_excluded_including_baseline':167076-n_before+n_removed,
            'rejections_by_shortest_arrow_path_length':dict(count_by_length),
            'used_edges_in_chosen_paths':[[x,y,n]for (x,y),n in sorted(used.items())],
            'fully_exhausted_orbits':[r['orbit']for r in orbits if not r['remaining_signed_hosts']],
            'mask_encoding':previous['mask_encoding'],'orbits':orbits,'ambient_completion_proved':False}
    a.output.write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
    print('Recomputed',len(edges),'useful implication sources. Distinct newly contradictory signed hosts:',n_removed,
          'remaining after these implications:',n_before-n_removed)


if __name__=='__main__':
    main()
