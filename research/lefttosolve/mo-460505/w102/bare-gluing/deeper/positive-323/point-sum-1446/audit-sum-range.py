"""Reconstruct all individual cases of a sealed bare-third-point range and independently validate exclusions."""
import argparse
from collections import Counter
import ctypes
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import runpy
import sys


def need(condition,msg):
    if not condition:raise ValueError(msg)


def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('canonical','geometry','checker','bank','ranges','conditional','output'):
        p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--start',type=int,required=True);p.add_argument('--end',type=int,required=True)
    a=p.parse_args()
    sys.path.insert(0,str(a.geometry.resolve()))
    from verify_wide import source_table,sub,replay
    from advance import cut_certificate
    base=source_table(a.canonical,323)
    require_hash='9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862'
    need(sha256(a.checker.read_bytes()).hexdigest()==require_hash,'Unrecognized pinned compiler image')
    lib=ctypes.CDLL(str(a.checker.resolve()));table=ctypes.c_short*2187
    check=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'))['check']
    bank=json.loads(a.bank.read_bytes())['proof_bank'];ranges={};conditional={};counter=Counter()
    direct={};geometry={};passed=[];expensive=0
    for low in range(a.start,a.end,64):
        high=min(low+64,a.end);name=f'{low:04}-{high:04}'
        original=(a.ranges/('sums-'+name+'.json')).read_bytes();geom=(a.conditional/('geometry-'+name+'.json')).read_bytes()
        X=json.loads(original);Y=json.loads(geom);ranges[name]=sha256(original).hexdigest();conditional[name]=sha256(geom).hexdigest()
        need(X['sum_range_half_open']==Y['sum_range_half_open']==[low,high] and Y['canonical_input_sha256']==ranges[name],'Interval hash mismatch')
        need([r[0] for r in X['rows']]==list(range(low,high)),'Wrong case order')
        need([r['sum'] for r in Y['rows']]==[r[0] for r in X['rows']if r[2]=='survived'],'Conditional domain differs')
        mapped={r['sum']:r for r in Y['rows']}
        for r in X['rows']:
            t,z,stage=r[:3];d=1446;need(z==sub(t,d),'Wrong translated third point');pts=(0,d,z)
            if len(set(pts))<3:
                need(stage=='repeated point','Repeated point not reported');counter[stage]+=1;continue
            differences=sorted({sub(x,y)for x,y in combinations(pts,2)}|{sub(y,x)for x,y in combinations(pts,2)})
            conflicts=[[v,base[v]]for v in differences if v in base and base[v]!=t]
            if conflicts:
                need(stage=='prescribed line conflict' and conflicts==r[3],'Incorrect known-line conflict')
                counter[stage]+=1;continue
            D=dict(base);D.update((v,t)for v in differences)
            if t==0:
                need(stage=='sparse geometric obstruction' and replay(D,bank[r[3]]['certificate'])==r[4],'Incorrect singleton exclusion')
                counter[stage]+=1;continue
            if stage=='mandatory triangle':
                code=r[3];w=r[4];cert=cut_certificate(D,[0,w[0],w[1]],code)
                need(cert['size']==w[2],'Triangle witness size differs')
                direct[t]=cert;counter[stage+':'+str(code)]+=1;continue
            raw=table(*(D.get(v,-1) for v in range(2187)))
            actual=check(lib,raw);expensive+=1
            need(tuple(r[2:])==actual,'Non-triangle mathematical result differs')
            if stage!='survived':
                counter[stage+':'+str(r[3])]+=1;continue
            g=mapped[t]
            if g['status']=='EXCLUDED':
                h=g['proof_sha256'];cert=Y['certificates'][h]
                need(sha256(canon(cert)).hexdigest()==h and replay(D,cert)==g['kind'],'Invalid physical conditional proof')
                geometry[t]={'sha256':h,'obstruction':g['kind']}
                counter['independent conditional '+g['kind']]+=1
            else:
                need(g['status']=='UNRESOLVED','Unrecognized conditional outcome')
                passed.append(t);counter['still unresolved after canonical and conditional checks']+=1
        print('Independently audited sum ranges through',high,flush=True)
    total=a.end-a.start;need(sum(counter.values())==total,'Some hypotheses are unclassified')
    result={'sample':323,'projective_direction':1446,'sum_range_half_open':[a.start,a.end],'scoped_candidate_labels':total,
            'signed_range_sha256':ranges,'conditional_range_sha256':conditional,'original_source_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
            'independent_join_verifier_commit':'43632892ae860022331c6357198d9d4972ce89c4','checker_sha256':require_hash,
            'outcomes':dict(counter),'canonical_nontriangle_statuses_recomputed':expensive,'explicit_mandatory_triangle_proofs':direct,
            'verified_conditional_exclusions':geometry,'remaining_sum_labels':passed,'ambient_completion_proved':False}
    a.output.write_bytes(canon(result)+b'\n')
    print('Audited',total,'labels;',len(direct),'independent direct traces;',len(geometry),'conditional proofs;',len(passed),'unresolved.')


if __name__=='__main__':main()
