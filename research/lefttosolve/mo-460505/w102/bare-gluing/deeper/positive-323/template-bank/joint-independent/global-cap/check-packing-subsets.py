"""Search signed subsets of non-greedy packings; verify a passing prefix from physical triples."""
import argparse
import ctypes
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import random
import runpy
import tempfile


def data(path):
    return json.loads(path.read_bytes())


def compact(x):
    return json.dumps(x,separators=(',',':'),sort_keys=True).encode()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('canonical','algebra','checker','packings','output'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--seed',type=int,required=True);p.add_argument('--limit',type=int,required=True)
    p.add_argument('--continue-from',type=Path)
    p.add_argument('--mixed',action='store_true',help='Mix compatible hosts across all packings')
    for n in ('crosswalk','clauses','expanded','shortdomain'):p.add_argument('--'+n,type=Path)
    a=p.parse_args();rng=random.Random(a.seed)
    q=data(a.packings);geo=runpy.run_path(str(a.algebra));driver=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'))
    bare,original=geo['bare'](a.canonical);pg,add,sub,neg=geo['pg'],geo['add'],geo['sub'],geo['NEG'];need=geo['require']
    binary_sha=sha256(a.checker.read_bytes()).hexdigest();need(binary_sha=='9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862','Wrong compiled checker')
    dll=ctypes.CDLL(str(a.checker.resolve()));arr=ctypes.c_short*2187
    model=driver['make_base'](323)
    def decode(n):return [(n//(3**i))%3 for i in range(6,-1,-1)]
    def key(row):return (row['orbit'],row['signed_id'])
    def record(row):
        return {'orbit':row['orbit'],'vertex_v':decode(row['v']),'vertex_a':decode(row['a']),'signs':[row['sign_a'],row['sign_v']]}
    def local(row):
        i=row['orbit'];h=pg(original[i][1]);v=row['v'];a0=row['a']
        W=geo['span'](h,v,a0)
        A=geo['directions'](geo['span'](h,a0))-{a0};B=geo['directions'](geo['span'](a0,v))-{v}
        shorts=geo['directions'](W)-original[i][0]-A-B
        t={}
        for d,s in [(h,neg[a0] if row['sign_a'] else a0),(a0,neg[v] if row['sign_v'] else v)]:
            geo['assign'](t,[0,d,sub(s,d)])
        for d in shorts:geo['assign'](t,[0,d,neg[d]])
        need(len(W)==27 and len(shorts)==4 and len(t)==20,'Invalid intrinsic signed host')
        return t
    pool={}
    packs=[]
    for row in [q['best']]+q['other_packings']:
        pack=[]
        for host in row['selected']:
            k=key(host);T=local(host)
            if T.get(443)==0:continue
            pool[k]=(host,T);pack.append(k)
        if pack:packs.append(pack)
    sparse=[];extra_bits={};shortset={};spaces={}
    if a.mixed:
        from base64 import b64decode
        from zlib import decompress
        live_input=data(a.crosswalk)
        live={r['orbit']:int.from_bytes(decompress(b64decode(r['signed_masks']['survives_all_three'])),'little') for r in live_input['per_orbit']}
        mask_sources=[('bose','096a5f411455b16fb8f71653c16e27802d4cc7ce5678ebab6115f5ce190ab4ec'),
                      ('pencil','3ec974818437db0dd971295190af245c8946145788d7de2a852f2130faf52b64'),
                      ('symmetric','034d65a5daaf7928c69b019d47304aa23cf932861316e2633508481f31cd765f')]
        components=[]
        for name,wanted in mask_sources:
            bitset=decompress(b64decode(data(a.shortdomain/(name+'-forbidden-sums.json'))['bitmask_zlib_base64']))
            need(sha256(bitset).hexdigest()==wanted,'Changed unconditional signed defect input')
            components.append(bitset)
        bans=bytes(x|y|z for x,y,z in zip(*components))
        all_rules=(data(a.clauses/'forbidden-conjunctions.json')['clauses']+data(a.clauses/'minimized-deeper-bank.json')['forbidden_conjunctions']+
                   data(a.expanded)['forbidden_conjunctions'])
        rules=[tuple(map(tuple,c['required_extra_projective_defects'])) for c in all_rules]
        need(len(set(tuple(sorted(r)) for r in rules))==56,'Incorrect sparse inputs')
        fact={f:j for j,f in enumerate(sorted(set(x for r in rules for x in r)))}
        sparse=[sum(1<<fact[x] for x in r) for r in rules]
        source=dict(pool);pool={}
        for (i,sid),(first,_) in source.items():
            for sign in range(4):
                newid=4*((sid-1)//4)+sign+1;k=i,newid
                if not (live[i]>>(newid-1))&1 or k in pool:continue
                sa,sv=divmod(sign,2);row={**first,'signed_id':newid,'sign_a':sa,'sign_v':sv}
                T=local(row)
                if T.get(443)==0 or any(bans[(pg(d)*2187+s)//8]&(1<<((pg(d)*2187+s)%8)) for d,s in T.items()):continue
                bits=sum(1<<fact[(d,s)]for d,s in T.items() if (d,s) in fact)
                if any(bits&mask==mask for mask in sparse):continue
                pool[k]=(row,T);extra_bits[k]=bits
                shortset[k]={d for d,s in T.items()if s==0 and pg(d)==d}
                spaces[k]=geo['directions'](geo['span'](row['a'],row['v'],original[i][1]))
        packs=[list(pool)]
    def fits(keys):
        if not a.mixed:return True
        if len({h[0]for h in keys})!=len(keys):return False
        for h,k in combinations(keys,2):
            common=spaces[h]&spaces[k]
            if len(common)>1 or common-(shortset[h]&shortset[k]):return False
        S={1}.union(*(shortset[h] for h in keys))
        if any(pg(add(x,y)) in S or pg(sub(x,y)) in S for x,y in combinations(S,2)):return False
        union=0
        for h in keys:union|=extra_bits[h]
        return not any(union&r==r for r in sparse)
    tested={};passing=[];good_sets={};depths={};bad_core=set();best=[];best_row=None
    def test(members):
        k=tuple(sorted(members))
        if k in tested:return tested[k]
        D=dict(bare)
        for h in members:
            for u,t in pool[h][1].items():
                if D.setdefault(u,t)!=t:return False
        table=arr(*(D.get(j,-1) for j in range(2187)))
        stage,code,stats=driver['check'](dll,table)
        ok=(code==0);tested[k]=ok
        d=depths.setdefault(len(members),{});d[stage]=d.get(stage,0)+1
        if ok:
            good_sets[k]=(stage,code,stats);passing.append(k)
        else:
            bad_core.add(k)
        return ok
    def verify(members):
        D=dict(bare)
        hosts=[pool[k][0] for k in members]
        for k in members:D.update(pool[k][1])
        records=[record(h) for h in hosts]
        with tempfile.TemporaryDirectory() as td:
            root=Path(td);path=root/'base.json';path.write_bytes(compact(model))
            table,local_receipt=driver['reconstructed_table'](root,a.checker.resolve(),path,records)
        target=[D.get(j,-1) for j in range(2187)]
        need(target==table,'Third-party signed defect reconstruction differs')
        stage,code,stats=driver['check'](dll,arr(*table))
        need(stage=='survived' and code==0,'Best prefix did not survive independent reconstruction')
        return {'selected':hosts,'canonical_host_records':records,'independent_local_receipt':local_receipt,
                'checker':[stage,code,stats],'physical_table_sha256':sha256(compact(sorted(D.items()))).hexdigest()}
    def persist():
        result={'sample':323,'seed':a.seed,'packings_source_sha256':sha256(a.packings.read_bytes()).hexdigest(),'checker_sha256':binary_sha,
                'limit':a.limit,'total_distinct_exact_checks':len(tested),'outcomes_by_prefix_size':depths,'best':best_row,
                'trial_keys':[[list(pair)for pair in k] for k in tested],'accepted_trial_indices':[j for j,k in enumerate(tested) if tested[k]],
                'inherited_trial_keys':inherited,'resume_source_sha256':sha256(a.continue_from.read_bytes()).hexdigest() if a.continue_from else None,
                'mixed_assignment':a.mixed,'available_signed_host_count':len(pool),'component_packings':len(packs),'ambient_completion_proved':False}
        tmp=a.output.with_suffix('.tmp');tmp.write_bytes(compact(result)+b'\n');tmp.replace(a.output)
    inherited=0
    if a.continue_from:
        old=data(a.continue_from)
        need(old['checker_sha256']==binary_sha,'Wrong prior checker')
        for j,row in enumerate(old['trial_keys']):
            k=tuple(tuple(z) for z in row)
            if not all(z in pool for z in k) or not fits(k):continue
            accepted=j in old['accepted_trial_indices']
            tested[k]=accepted;inherited+=1
            if accepted:passing.append(k)
            else:bad_core.add(k)
    if passing:
        best=list(max(passing,key=len));best_row=verify(best);persist()
    stalls=0
    while len(tested)<a.limit and stalls<120:
        before=len(tested)
        pk=rng.choice(packs);rng.shuffle(pk)
        candidates=[x for x in pk if not (x,) in tested or tested[x,]]
        good=[k for k in passing if set(k)<=set(candidates)]
        if good and rng.random()<.86:
            initial=list(max(rng.sample(good,min(10,len(good))),key=len))
        else:initial=[]
        for h in candidates:
            if len(tested)>=a.limit:break
            if h in initial:continue
            extended=tuple(sorted([*initial,h]));poolset=set(extended)
            if not fits(extended) or any(set(t)<=poolset for t in bad_core):continue
            if test(extended):
                initial=list(extended)
                if len(initial)>len(best):
                    best=initial;best_row=verify(best);persist()
                    print('Canonical passing depth',len(best),'checks',len(tested),'rows',best,flush=True)
        stalls=stalls+1 if len(tested)==before else 0
        if len(tested)//50!=before//50:persist()
    persist();print('Final checks',len(tested),'best',len(best),'stalls',stalls,flush=True)


if __name__=='__main__':
    main()
