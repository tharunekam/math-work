"""Independently enumerate projective exact covers and replay physical line certificates."""
import argparse
from collections import Counter
import ctypes
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import runpy


def require(value, message):
    if not value:
        raise ValueError(message)


def packed(value):
    return json.dumps(value,sort_keys=True,separators=(',',':')).encode()


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def small_add(a,b):
    return sum(((a//(3**k)+b//(3**k))%3)*3**k for k in range(4))


ADD=[[small_add(a,b) for b in range(81)] for a in range(81)]


def add(a,b):
    return 81*ADD[a//81][b//81]+ADD[a%81][b%81]


NEG=[add(a,a) for a in range(2187)]


def sub(a,b):
    return add(a,NEG[b])


def pg(a):
    return min(a,NEG[a])


def span(*basis):
    points={0}
    for v in basis:
        points={add(x,d) for x in points for d in (0,v,NEG[v])}
    return frozenset(points)


def directions(points):
    return frozenset(map(pg,points))-{0}


def line_from_triple(points):
    x,y,z=points
    require(len(set(points))==3,'Repeated Steiner point')
    arms=frozenset(pg(sub(a,b)) for a,b in combinations(points,2))
    return arms,add(x,add(y,z))


def assign(table,points):
    arms,total=line_from_triple(points)
    for v in arms:
        for d in (v,NEG[v]):
            require(table.setdefault(d,total)==total,'Two prescribed lines disagree')
    return arms,total


def bare(canonical):
    s=json.loads((canonical/'rigid-bose-screen.json').read_bytes())['survivors'][323]
    points=[sum(c*3**k for k,c in enumerate(reversed(row)))*3 for row in s['rows']]
    t={};assign(t,[0,1,2]);orbits=[]
    for a,b,c in s['specification']:
        pts=[points[i]+(s['phases'][i]+inc)%3 for i,inc in [(a,0),(b,0),(c,1)]]
        arms,total=assign(t,pts)
        orbits.append((arms,total))
    require(len(t)==218 and len(orbits)==36,'Invalid bare source')
    return t,orbits


def projective_partitions():
    points=directions(range(27))
    lines=frozenset(directions(span(a,b)) for a,b in combinations(points,2))
    require(len(lines)==13 and all(len(L)==4 for L in lines),'Invalid incidence')
    blocks={frozenset(tri):next(iter(L-set(tri))) for L in lines for tri in combinations(L,3)}
    partitions=[]
    def enumerate_covers(remaining,short,long):
        if not remaining:
            partitions.append((tuple(short),tuple(long)))
            return
        u=min(remaining)
        enumerate_covers(remaining-{u},[*short,u],long)
        for tri in blocks:
            if u in tri and tri<=remaining:
                enumerate_covers(remaining-tri,short,[*long,tri])
    enumerate_covers(points,[],[])
    def closed(short,long):
        return any(all(not tri&L or blocks[tri] in L for tri in long) for L in lines)
    admissible=Counter(len(long) for short,long in partitions if not closed(short,long))
    require(len(partitions)==1756 and admissible=={3:468},'Generic exhaustive covers disagree')
    return points,lines,blocks,partitions,dict(Counter(len(long) for _,long in partitions)),admissible


def third(table,a,b):
    return sub(table[sub(a,b)],add(a,b))


def noncollinear(table,xyz):
    require(len(set(xyz))==3,'Degenerate triangle')
    _,s=line_from_triple(xyz)
    return any(sub(x,y) in table and table[sub(x,y)]!=s for x,y in combinations(xyz,2))


def generated(table,seed,cut=None):
    known=set(seed);points=list(seed);steps=[]
    for i,b in enumerate(points):
        for a in points[:i]:
            if sub(a,b) not in table:continue
            z=third(table,a,b)
            if z in known:continue
            known.add(z);points.append(z);steps.append([a,b,z])
            if cut and len(points)>=cut:return known,steps
    return known,steps


def physical_gluing(table,proof):
    seed=proof['seed']
    require(noncollinear(table,seed),'Invalid gluing plane seed')
    H=set(seed)
    for step in proof['steps']:
        mode=step['type']
        if mode=='join':
            a,b=step['pair'];z=step['point']
            require(a!=b and {a,b}<=H and z not in H and third(table,a,b)==z,'Gluing join incorrect');H.add(z)
        elif mode=='glue':
            xyz=step['fragment_seed'];shared=step['shared']
            require(noncollinear(table,xyz),'Fragment seed is collinear')
            pts,_=generated(table,xyz)
            require(len(set(shared))==len(shared) and set(shared)<=pts&H and
                    (len(shared)==4 or len(shared)==3 and noncollinear(table,shared)),'No forced common plane')
            H.update(pts)
        else:raise ValueError('Unsupported geometric step '+mode)
    require(len(set(proof['endpoint']))==28 and set(proof['endpoint'])<=H,'Missing oversized endpoint')
    return len(H)


def physical_nines(table,lines):
    result=[]
    for P in lines:
        W={0}|set(P)|{NEG[u] for u in P}
        require(len(W)==9,'Improper vector line')
        if all(third(table,a,b) in W for a,b in combinations(W,2)):
            result.append(sorted(P))
    return sorted(result)


def triangle_sizes(table,space):
    # Translation normalizes one vertex to zero. The join map on all
    # 351 unordered pairs was checked independently in the caller.
    join={(a,b):third(table,a,b) for a in space for b in space if a!=b}
    counts=Counter()
    for a,b in combinations(sorted(space-{0}),2):
        if join[(0,a)]==b:
            continue
        pts=[0,a,b];known=set(pts)
        for i,x in enumerate(pts):
            for y in pts[:i]:
                z=join[(x,y)]
                if z not in known:
                    known.add(z);pts.append(z)
            if len(known)==len(space):break
        counts[len(known)]+=1
    require(sum(counts.values())==312,'Missing normalized noncollinear triangle')
    return dict(counts)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('canonical','checker','reference','ranges','direct','translated','glues','output'):
        p.add_argument('--'+k,type=Path,required=True)
    args=p.parse_args()
    base,original=bare(args.canonical)
    apoints,alines,blocks,partitions,partition_counts,admissible=projective_partitions()
    ref=json.loads(args.reference.read_bytes())
    require(digest(args.reference)=='d0efcc7b7ceab954b66718652f759932d8499623ac8eb4184fca12f953252c8a',
            'Unexpected reference census')
    if args.ranges.is_file():
        require(digest(args.ranges)=='c9eacf804953795006c45824235cab719b5bc2c70c943c926a233e5ff4a235ee',
                'Unexpected aggregate of original interval files')
        pieces=json.loads(args.ranges.read_bytes())['interval_files']
        hashes={row['file']:row['sha256'] for row in pieces}
    else:
        files=sorted(args.ranges.glob('*.json'))
        hashes={f.name:digest(f) for f in files}
        pieces=[json.loads(f.read_bytes()) for f in files]
    require(hashes==ref['domain_sum_ranges'],'Scope range hashes disagree')
    domain=[r['sum'] for piece in pieces for r in piece['rows'] if r['status']=='UNRESOLVED']
    require(len(set(domain))==len(domain)==240 and all(0<=t<512 for t in domain),'Invalid scope')
    hits={}
    for t in domain:
        G,s=line_from_triple([0,1446,sub(t,1446)])
        require(s==t and len(G)==3,'Invalid new long orbit')
        supports=[(K,k) for K,k in original if (G|{pg(s)}) & (K|{pg(k)})]
        if supports:
            require(len(supports)==1,'Multiple bare long supports')
            hits[t]=(G,*supports[0])
    require(set(map(str,hits))==set(ref['cases']) and len(hits)==20,'Forced-host domain differs')
    known=set(json.loads(args.direct.read_bytes())['excluded_short_directions'])
    known.update(json.loads(args.translated.read_bytes())['additional_forbidden_shorts']);known.add(1446)
    require(len(known)==126,'Forbidden short domain')
    require(digest(args.checker)==ref['checker_sha256']=='9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862','Unexpected checker')
    check=runpy.run_path(str(args.canonical/'screen-one-bose-orbit.py'))['check']
    dll=ctypes.CDLL(str(args.checker.resolve()))
    arr=ctypes.c_short*2187
    ambient_pg=directions(range(2187))
    allrows={};row_summary=Counter();outcomes={}
    for s,(G,K,k) in sorted(hits.items()):
        reference=ref['cases'][str(s)];g=G|{pg(s)};kline=K|{pg(k)}
        intersect=g&kline
        require(len(intersect)==1 and not G&K and len(intersect&(G|K))==1,'Common points do not certify equality')
        u=next(iter(intersect))
        require((u in G and s!=0) or (u in K and k!=0),'Cannot prove 0,+u,-u noncollinear')
        c=min(kline-g)
        candidates={span(1446,s,z) for z in ambient_pg-g}
        covered=[W for W in candidates if kline<=directions(W)]
        require(len(candidates)==121 and len(covered)==1 and len(covered[0])==27,'No unique vector host')
        W=covered[0]
        require(sorted(directions(W))==reference['forced_vector_host'] and sorted(g)==reference['new_support']
                and sorted(kline)==reference['prior_support'] and sorted(intersect)==reference['shared'] and reference['prior_sum']==k,
                'Independent geometry differs')
        def embed(x):
            return add((0,1446,NEG[1446])[x%3],add((0,s,NEG[s])[x//3%3],(0,c,NEG[c])[x//9]))
        require({embed(x) for x in range(27)}==W,'Bad coordinate bijection')
        local={u:pg(embed(u)) for u in apoints};back={y:x for x,y in local.items()}
        def block(local_points):return frozenset(local[x] for x in local_points)
        A=frozenset(back[x] for x in G);B=frozenset(back[x] for x in K)
        fixed={A:s,B:k}
        lines=[block(L) for L in alines]
        truth={(tuple(r['arms']),r['sum']):r for r in reference['signed_placements']}
        results=[];extra=Counter()
        for short,long in partitions:
            if A not in long or B not in long:continue
            extras=[q for q in long if q not in fixed]
            for signs in product((1,-1),repeat=len(extras)):
                table=dict(base);assigned=dict(fixed)
                for q,sign in zip(extras,signs):
                    v=local[blocks[q]];assigned[q]=v if sign==1 else NEG[v]
                for q,total in assigned.items():
                    d=local[min(q)]
                    tri=[0,d,sub(total,d)]
                    arms,actual=assign(table,tri)
                    require(arms==block(q) and actual==total,'Independent three-edge orbit reconstruction failed')
                shorts=sorted(block(short))
                for d in shorts:assign(table,[0,d,NEG[d]])
                require(all(d in table for d in W-{0}),'Incomplete host')
                # At order 27, the Steiner join must remain internal, and involutive at every base point.
                require(all((z:=third(table,a,b)) in W-{a,b} and third(table,a,z)==b
                            for a,b in combinations(W,2)),'Invalid Steiner restriction')
                closed=physical_nines(table,lines)
                if len(long)!=3:
                    require(bool(closed),'A partition of a different size passed all vector nine-spaces')
                    extra[len(long)]+=1;continue
                q,=extras;key=(tuple(sorted(block(q))),assigned[q])
                r=truth[key]
                require(r['short']==shorts,'Four native directions disagree')
                rec={'arms':list(key[0]),'sum':key[1],'short':shorts,
                     'table_sha256':sha256(packed(sorted(table.items()))).hexdigest()}
                clashes=sorted(known&set(shorts))
                rec['intrinsic_triangle_sizes']=triangle_sizes(table,W)
                require(closed or rec['intrinsic_triangle_sizes']=={27:312},'Nonvector local triangle obstruction')
                if closed:
                    status='closed nine-point vector subspace'
                    require(r['projective_line'] in closed,'Published nine-space is not physically closed on all 36 pairs')
                    rec['closed_vector_line']=closed[0]
                elif clashes:
                    status='forbidden short direction'
                    require(clashes==r['directions'],'Clashes differ');rec['unary_obstructions']=clashes
                else:
                    status,code,detail=check(dll,arr(*(table.get(j,-1) for j in range(2187))))
                    require((code,detail)==(r['code'],r['details']),'Compiled signature mismatch')
                    rec.update(code=code,details=detail)
                    if status=='mandatory triangle':
                        seed=[0,*detail[:2]]
                        require(noncollinear(table,seed),'No noncollinear seed')
                        pts,steps=generated(table,seed,28)
                        require(len(pts)==detail[2] and ((code==1 and len(pts)==28) or (code==2 and 3<len(pts)<27 and
                                all(sub(a,b) in table and third(table,a,b) in pts for a,b in combinations(pts,2)))),'Bad direct certificate')
                        rec['triangle']={'seed':seed,'steps':steps,'size':len(pts)}
                    if status=='translated planes and host existence':
                        name=f'{s}-{assigned[q]}.json'
                        source=args.glues/name
                        if args.glues.is_file() or source.exists():
                            glue=(json.loads(args.glues.read_bytes())[name] if args.glues.is_file() else json.loads(source.read_bytes()))
                            require(glue['fixed_host_id']==name[:-5] and glue['assumed_short'] is None,'Wrong gluing reference')
                            rec['gluing']=glue['physical_contradiction']
                            rec['verified_gluing_points']=physical_gluing(table,rec['gluing'])
                        else:
                            require(not reference['all_placements_excluded'],'Missing physical proof for a total exclusion')
                require(status==r['status'],'Independent signed classification differs')
                rec['status']=status;results.append(rec);row_summary[status]+=1
        require(len(results)==len(truth)==len({(tuple(r['arms']),r['sum']) for r in results})==10,'Lost signed placement')
        n_survive=sum(r['status']=='survived' for r in results)
        require(bool(n_survive)!=reference['all_placements_excluded'],'Incorrect total exclusion')
        outcomes[s]=n_survive
        allrows[s]={'unique_vector_host':sorted(directions(W)),'number_of_vector_hosts_through_new_support':len(candidates),
                    'new_support':sorted(g),'old_support':sorted(kline),'old_sum':k,'shared_noncollinear_affine_direction':u,
                    'all_other_block_counts_with_closed_nine':dict(extra),'surviving_signed_local_tables':n_survive,
                    'signed_completions':sorted(results,key=lambda q:(q['arms'],q['sum']))}
    out={'sample':323,'direction':1446,'prior_inputs':{'canonical_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
         'complete_reference_sha256':digest(args.reference),'short_direct_sha256':digest(args.direct),'short_translated_sha256':digest(args.translated),
         'checker_sha256':digest(args.checker),'scope_range_sha256':ref['domain_sum_ranges']},
         'all_disjoint_projective_partitions_by_long_count':partition_counts,'vector_nine_free_partitions_by_long_count':admissible,
         'signed_totals':row_summary,'unexcluded_input_labels':len(domain),'forced_vector_hosts':len(hits),
         'all_signed_placements_excluded':[s for s,n in outcomes.items() if n==0],'sums_with_surviving_signed_tables':{s:n for s,n in outcomes.items()if n},
         'cases':allrows,'ambient_completion_proved':False}
    require(out['all_signed_placements_excluded']==ref['excluded_labels'],'Total exclusions differ')
    args.output.write_bytes(packed(out)+b'\n')
    print('Projective partitions:',partition_counts,'9-free:',admissible)
    print('Twenty hosts; 200 signed completions:',row_summary)
    print('All signed completions excluded:',out['all_signed_placements_excluded'])


if __name__=='__main__':
    main()
