"""Crosswalk canonical signed native hosts of rooted specimen 323 against two geometric screens."""
import argparse
from base64 import b64decode, b64encode
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import runpy
import tempfile
from zlib import compress, decompress


def check(ok,message):
    if not ok:
        raise ValueError(message)


def packed(value):
    return json.dumps(value,sort_keys=True,separators=(',',':')).encode()


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def keyline(x,y,pg,add,sub):
    # The common affine direction of an equally spaced triple is a singleton.
    if x==y:return (x,)
    return tuple(sorted((x,y,pg(add(x,y)),pg(sub(x,y)))))


def compressed(mask,length):
    return b64encode(compress(mask.to_bytes((length+7)//8,'little'),9)).decode()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('canonical','algebra','shortdomain','historic','screen','output'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--new-tuples',type=Path,help='Optional original 36-line signed tuple output from the independent program')
    a=p.parse_args()
    geo=runpy.run_path(str(a.algebra));pg,sub,add,neg=geo['pg'],geo['sub'],geo['add'],geo['NEG']
    @lru_cache(maxsize=65536)
    def support(x,y):
        return keyline(x,y,pg,add,sub)
    bare,orbits=geo['bare'](a.canonical)
    original=read(a.historic)
    input_bytes=a.screen.read_bytes()
    screen=json.loads(input_bytes)
    if screen.get('encoding')=='zlib+base64':
        input_bytes=decompress(b64decode(screen['data'],validate=True))
        check(len(input_bytes)==screen['length'] and sha256(input_bytes).hexdigest()==screen['sha256'],'Wrong packed screen')
        screen=json.loads(input_bytes)
    screen_sha256=sha256(input_bytes).hexdigest()
    check(screen_sha256=='560f513287772c4fa4a9999215e7de4cd4aa1e83a7b8d3404feceb7ec1b40d81','Unexpected published screen')
    check(original['sample']==screen['sample']==323 and original['total_excluded_including_baseline']==39816,'Wrong original domain')
    verify=runpy.run_path(str(a.shortdomain/'verify-nonvector-fragments.py'))['checked_rows']
    direct=read(a.shortdomain/'direct-census.json')
    negative=read(a.shortdomain/'bare-unconditional-merged-planes.json')
    archive=read(a.shortdomain/'nonvector-fragments.json')
    fragments=verify(direct,negative,archive)
    extra=read(a.shortdomain/'merged-unary-obstructions.json')
    known_shorts=set(direct['excluded_short_directions'])|{1446}|set(read(a.shortdomain/'translated-census.json')['additional_forbidden_shorts'])
    known_shorts.update(r['direction'] for r in extra['records'])
    check(len(known_shorts)==129,'Wrong nonshort list')
    prior_bans={(pg(d),f['possible_line_sum']) for f in negative['facts'] for d in f['required_signed_differences']}
    cells=read(a.shortdomain/'nonvector-forbidden-sums.json')
    bits=decompress(b64decode(cells['bitmask_zlib_base64'],validate=True))
    check(cells['mask_dimensions']==[2187,2187] and sum(x.bit_count() for x in bits)==120375 and
          sha256(bits).hexdigest()==cells['bitmask_sha256']=='77714aee3624dc563eabe973a899568d0de78a7f175176e5327e8e5d8f8d5349','Wrong negative defect mask')
    def banned(d,s):
        j=d*2187+s
        return bool(bits[j//8]&(1<<(j%8)))

    implied=defaultdict(dict)
    triples=0
    for idx,(_,F,_) in enumerate(fragments):
        for x,y,z in combinations(F,3):
            arms={pg(sub(y,x)),pg(sub(z,x)),pg(sub(z,y))}
            arms_sorted=sorted(arms)
            U=support(arms_sorted[0],arms_sorted[-1])
            S=add(x,add(y,z))
            for d in arms:
                implied[U].setdefault((d,S),(idx,x,y,z))
            triples+=1
    n_req=sum(len(by_domain) for by_domain in implied.values())
    check((len(fragments),triples,n_req)==(3481,46335,109873),'Derived coset-triple requirements differ')
    check((screen['physical_certificate_rows'],screen['physical_triples'],screen['distinct_signed_requirements'])==
          (len(fragments),triples,n_req),'Wrong published geometric source')
    @lru_cache(maxsize=2048)
    def host_implications(direction_tuple):
        # The whole plane can be translated to the common coset of the three
        # fragment points. The fragment belongs to a different, nonvector
        # plane. Three distinct common points must make a geometric line.
        domains={(u,) for u in direction_tuple}
        domains.update(support(x,y) for x,y in combinations(direction_tuple,2))
        check(len(domains)==26,'Expected all thirteen point and thirteen line directions')
        return tuple((d,s,evidence) for key in sorted(domains) for (d,s),evidence in sorted(implied.get(key,{}).items()))

    canonical=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'))
    model=canonical['make_base'](323)
    with tempfile.TemporaryDirectory() as temp:
        path=Path(temp)/'base.json';path.write_bytes(packed(model))
        spec,opts=canonical['options_after'](path,[])
    labels=[sum(v*3**j for j,v in enumerate(reversed(vec))) for vec in spec['PG']]
    check(labels==sorted(labels) and all(pg(v)==v for v in labels),'Incorrect projective label encoding')
    new_by_line={tuple(v['G']):k for k,v in screen['results'].items() if v['type']=='original'}
    check(len(new_by_line)==36,'Incomplete new native domains')
    expected=None
    if a.new_tuples:
        check(digest(a.new_tuples)=='58cf3d364f9a0b43caa17ece44c7038736ac7a6a0f0b9902db1d75a851f44ad8','Unexpected original tuple source')
        expected={}
        for raw in a.new_tuples.read_bytes().splitlines():
            tag,rows=json.loads(raw)
            check(tag not in expected,'Repeated native scope')
            pool=set(map(tuple,rows));check(len(pool)==len(rows),'Repeated signed physical tuple')
            expected[tag]=pool
        check(set(expected)==set(new_by_line.values()),'Missing original orbit')
    old_only=[];representatives={};receipts=[];tot=Counter()
    for i,(G,oldsum) in enumerate(orbits):
        g=tuple(sorted(G|{pg(oldsum)}));tname=new_by_line[g]
        results=screen['results'][tname]
        check(oldsum==results['t'] and results['d'] in G,'Incorrect support correspondence')
        oldrow=original['orbits'][i]
        choices=sorted(opts[i],key=lambda r:r[3:])
        status0=int.from_bytes(bytes.fromhex(oldrow['remaining_hex']),'little')
        check(len(choices)==oldrow['unsigned_geometries'] and status0.bit_count()*4==oldrow['remaining_signed_hosts'],
              'Invalid prior per-orbit mask')
        n=len(choices)*4
        masks=defaultdict(int);aggregate=Counter();extra_found=set()
        h=pg(oldsum)
        for unsigned,(ns,short,fs,vi,ai) in enumerate(choices):
            v,a0=labels[vi],labels[ai]
            local_dirs=tuple(sorted(g+tuple(labels[j] for j in spec['names'](ns|short))))
            check(len(set(local_dirs))==13,'Native directions collide')
            A=set(support(h,a0))-{a0};B=set(support(a0,v))-{v};shorts=set(local_dirs)-G-A-B
            check(len(A)==len(B)==3 and shorts=={labels[j] for j in spec['names'](short)},'Canonical host mismatch')
            requirements=host_implications(local_dirs)
            was=bool((status0>>unsigned)&1)
            for sa,sv in product((0,1),repeat=2):
                signed_id=4*unsigned+2*sa+sv+1
                s1=neg[a0] if sa else a0;s2=neg[v] if sv else v
                table={d:oldsum for d in G}
                for d in A:table[d]=s1
                for d in B:table[d]=s2
                for d in shorts:table[d]=0
                check(len(table)==13 and all(d not in bare or bare[d]==s for d,s in table.items()),
                      'Signed host conflicts with prescribed input')
                why=next((['previous_nonshort',d] for d in sorted(shorts&known_shorts)),None)
                if why is None:
                    why=next((['previous_forbidden_sum',d,s] for d,s in table.items() if (d,s) in prior_bans),None)
                if why is None:
                    why=next((['nonvector_coset',d,s,table[d],list(proof)] for d,s,proof in requirements if table[d]!=s),None)
                new=why is None
                signed=(v,a0,sa,sv)
                if expected is not None:
                    check(new==(signed in expected[tname]),f'Canonical assignment mismatch on orbit {i}, case {signed_id}')
                third=next(((d,s) for d,s in sorted(table.items()) if banned(d,s)),None)
                more=third is not None
                flags={'old_survives':was,'fragment_screen_survives':new,'both_survive':was and new,
                       'negative_cell_hit':more,'survives_all_three':was and new and not more}
                for key,on in flags.items():
                    if on:masks[key]|=1<<(signed_id-1)
                category=('previous_' if was else 'previously_rejected_')+('passes_fragment' if new else 'fails_fragment')
                aggregate[category]+=1
                if was and new and more:aggregate['additional_negative_on_both_survivors']+=1
                if new:extra_found.add(signed)
                if not was and new:old_only.append([i,signed_id,list(signed)])
                if was and not new:
                    k=why[0]
                    if k not in representatives:
                        representatives[k]={'orbit':i,'signed_id':signed_id,'tuple':list(signed),'cause':why}
                if was and new and more and 'negative_cell' not in representatives:
                    representatives['negative_cell']={'orbit':i,'signed_id':signed_id,'tuple':list(signed),'cause':list(third)}
        if expected is not None:
            check(extra_found==expected[tname],'New-screen tuple falls outside canonical domain')
        check(len(extra_found)==results['signed_hosts'],'Reconstructed new orbit tally differs')
        aggregate.update({k:masks[k].bit_count() for k in ('old_survives','fragment_screen_survives','both_survive','negative_cell_hit','survives_all_three')})
        aggregate['signed_domain']=n;tot.update(aggregate)
        receipts.append({'orbit':i,'published_scope':tname,'counts':dict(aggregate),
                         'sorted_accepted_tuple_sha256':sha256(packed(sorted(extra_found))).hexdigest(),
                         'signed_masks':{k:compressed(v,n) for k,v in sorted(masks.items())}})
    check(tot['signed_domain']==167076 and tot['fragment_screen_survives']==116904 and tot['old_survives']==127260,
          'Original or independent total differs')
    check(tot['both_survive']==tot['survives_all_three']+tot['additional_negative_on_both_survivors'],'Additional mask cardinality differs')
    golden=sha256(packed(sorted([r['published_scope'],r['sorted_accepted_tuple_sha256']] for r in receipts))).hexdigest()
    check(golden=='c8023014cd3da672c780539bc30d7f90f3fdc6a044e10b416a54a06d24eb3448',
          'The 36 new accepted tuple sets disagree with the original physical tuples')
    result={'sample':323,'scope':'36 original native orbit domains only','canonical_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
            'earlier_screen_commit':'ecca4b50f0d37bc0a9b0982141315062b802c3a9','earlier_receipt_sha256':digest(a.historic),
            'nonvector_fragment_commit':'27d71686a8c7c40ce77423c6799938c838ef7419','negative_cell_commit':'eceb15dce9cc80145c037da38620eb12993b413f',
            'fragment_screen_summary_sha256':screen_sha256,'sorted_36_domain_tuple_digest':golden,'fully_certified_nonvector_fragment_rows':len(fragments),
            'physical_triples':triples,'distinct_incidence_requirements':n_req,'upgraded_negative_cells':120375,
            'totals':dict(tot),'previous_only_exclusions':old_only,
            'published_survivors_outside_the_canonical_domain':0,
            'representative_signed_placements':representatives,'per_orbit':receipts,
            'mask_encoding':'base64 of zlib-compressed bytes; bit (signed_id-1) is LSB-first in canonical one-based order 4*j+2*sign_a+sign_v+1',
            'ambient_completion_proved':False}
    a.output.write_bytes(packed(result)+b'\n')
    print(json.dumps(dict(tot),sort_keys=True),flush=True)


if __name__=='__main__':
    main()
