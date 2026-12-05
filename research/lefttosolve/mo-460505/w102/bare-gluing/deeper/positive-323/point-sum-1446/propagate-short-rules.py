"""Reconstruct the actual forced native directions in a canonical third-point interval."""
import argparse,ctypes,json,sys
from hashlib import sha256
from pathlib import Path

def req(ok,msg):
    if not ok:raise ValueError(msg)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for f in ('canonical','geometry','shortdomain','checker','sum-dir','output'):p.add_argument('--'+f,type=Path,required=True)
    a=p.parse_args()
    sys.path.insert(0,str(a.geometry));from verify_wide import source_table,sub,neg,rep
    rd=lambda f:json.loads(f.read_bytes());baseline=source_table(a.canonical,323)
    direct=rd(a.shortdomain/'direct-census.json');plane=rd(a.shortdomain/'planes/planes-complete.json')
    forbid=set(direct['excluded_short_directions'])|{1446}|set(plane['additional_forbidden_shorts'])
    rules={r['short_assumed']:r['inferred_shorts'] for f in (a.shortdomain/'planes').glob('planes-????-????.json') for r in rd(f)['cases'] if r['inferred_shorts']}
    table=ctypes.c_short*2187;witness=ctypes.c_int*7;stats=ctypes.c_longlong*3
    req(sha256(a.checker.read_bytes()).hexdigest()==plane['checker_sha256'],'Unexpected compiler image');lib=ctypes.CDLL(str(a.checker.resolve()))
    lib.one_short_pass.argtypes=[ctypes.POINTER(ctypes.c_short),ctypes.POINTER(ctypes.c_short),ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_longlong)]
    rows=[];raw_positives=0;parts={}
    for f in sorted(a.sum_dir.glob('sums-*.json')):
        cohort=rd(f);parts[f.name]=sha256(f.read_bytes()).hexdigest()
        for r in cohort['rows']:
            if r[2]!='survived':continue
            t,z,_,status,detail=r
            raw_positives+=1
            if not detail['inferred_native']:continue
            D=dict(baseline);points=(0,1446,z);req(z==sub(t,1446),'Wrong third point')
            for x in points:
                for y in points:
                    if x!=y:req(D.setdefault(sub(x,y),t)==t,'Conflicting signed line')
            nonshort={rep(k) for k,v in D.items()if v!=0}
            T=table(*(D.get(k,-1)for k in range(2187)));forced=set();rounds=[]
            for _ in range(1093):
                U=table();w=witness();s=stats();code=lib.one_short_pass(T,U,w,s)
                req(code==0,'Known canonical positive failed a necessary stage')
                fresh=[]
                for k in range(1,2187):
                    if T[k]==U[k]:continue
                    req(T[k]==-1 and U[k]==U[neg(k)]==0,'Unexpected entry in forced short loop')
                    if k<neg(k):fresh.append(k)
                rounds.append({'new':fresh,'statistics':list(s)})
                if not fresh:break
                forced.update(fresh);T=U
            req(len(forced)==detail['inferred_native'],'Recorded forced count differs')
            logical=set(forced)|{rep(k)for k,v in D.items()if v==0};edges=[]
            while True:
                implied={(d,e)for d in logical for e in rules.get(d,[])if e not in logical}
                if not implied:break
                edges+=sorted(implied);logical.update(e for d,e in implied)
            forbidden=sorted(logical&forbid);conflicts=sorted(logical&nonshort)
            rows.append({'sum':t,'third':z,'class_inferred_native':sorted(forced),'closure_rounds':rounds,'sparse_implications':edges,
                         'forbidden_forced_native':forbidden,'nonzero_assigned_direction_contradictions':conflicts,
                         'status':'EXCLUDED'if forbidden or conflicts else 'UNRESOLVED'})
    output={'sample':323,'direction':1446,'checker_sha256':plane['checker_sha256'],'original_source_commit':plane['source_commit'],
            'canonical_intervals':parts,'canonical_positive_count':raw_positives,'nonempty_forcing_count':len(rows),'rows':rows,
            'forbidden_short_count':len(forbid),'forbidden_sha256':sha256(json.dumps(sorted(forbid),separators=(',',':')).encode()).hexdigest(),
            'short_census_sha256':sha256((a.shortdomain/'direct-census.json').read_bytes()).hexdigest(),
            'translated_census_sha256':sha256((a.shortdomain/'planes/planes-complete.json').read_bytes()).hexdigest(),'ambient_completion_proved':False}
    a.output.write_text(json.dumps(output,sort_keys=True,separators=(',',':'))+'\n')
    print(raw_positives,len(rows),[(r['sum'],r['forbidden_forced_native'],r['nonzero_assigned_direction_contradictions']) for r in rows if r['status']=='EXCLUDED'])

if __name__=='__main__':main()
