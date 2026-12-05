"""Close every pair of generalized Pell orbits by exact positive linear forms."""
from pathlib import Path
import json,sys,gzip,hashlib
from exact_log import *
root=Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)
def logseed(x,y,l):
    if y<0:return sub(log_rational(l['k']**2,1),quadratic_log(x,-y,l['D']))
    return quadratic_log(x,y,l['D'])
def main(t,suffix):
    rs=json.loads((root/f'paired-legs-{t}{suffix}.json').read_text())
    output=[];count=0;bigq=0;c0=1;unit_max=0
    cached={}
    for idx,r in enumerate(rs):
        l,h=r['legs'];L=quadratic_log(l['E'],l['F'],l['D']);R=quadratic_log(h['E'],h['F'],h['D'])
        assert min(L[0],R[0])>K
        tau=ratio(L,R);fixed=log_rational(h['h'],l['h']);t0=[];t1=[]
        for leg,ll in [(l,t0),(h,t1)]:
            assert leg['k']<10**15 and leg['h']<10**25 and leg['g']<10**15
            unit_max=max(unit_max,leg['E'].bit_length()+1)
            for x,y in leg['seeds']:
                v=logseed(x,y,leg)
                assert max(abs(v[0]),abs(v[1]))<10**6*K
                ll.append(v)
        table=[]
        for a in t0:
            num=add(fixed,a)
            for b in t1:
                mu=ratio(sub(num,b),R)
                key=(tau,mu)
                if key not in cached:cached[key]=reduced_bound(tau,mu,10**50)
                p,q,k=cached[key]
                table.append([p,q,k]);count+=1;bigq=max(bigq,q)
        output.append(dict(squarefree=r['squarefree'],certificates=table))
        print(t,idx,len(table),flush=True)
    assert unit_max<10**5 and bigq<10**115
    f=root/f'paired-log-{t}{suffix}.jsonl.gz'
    raw=b''.join((json.dumps(z,separators=(',',':'))+'\n').encode() for z in output)
    f.write_bytes(gzip.compress(raw,mtime=0))
    projected=json.loads((root/f'pell-projection-{t}-1000.json').read_text())
    summary=dict(t=t,classes=len(rs),representative_pairs=count,max_denominator=str(bigq),max_unit_bits=unit_max,
                 positive_inputs=[v[0] for v in projected['marks']],finite_checked_bound=projected['bound'],
                 certificate_sha256=hashlib.sha256(raw).hexdigest())
    (root/f'paired-summary-{t}{suffix}.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary['representative_pairs'],summary['max_unit_bits'],summary['max_denominator'])
if __name__=='__main__':main(sys.argv[1],'-all' if len(sys.argv)>2 and sys.argv[2]=='all' else '')
