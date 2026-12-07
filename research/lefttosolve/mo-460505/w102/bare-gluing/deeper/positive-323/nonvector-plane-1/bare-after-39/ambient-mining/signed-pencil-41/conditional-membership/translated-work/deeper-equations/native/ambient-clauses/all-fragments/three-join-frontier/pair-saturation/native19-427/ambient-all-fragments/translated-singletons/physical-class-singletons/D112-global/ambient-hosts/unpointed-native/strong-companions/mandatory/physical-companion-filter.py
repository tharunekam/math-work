"""Replay individual table rejections and record original signed incompatibility coordinates."""
import argparse,hashlib,json
from pathlib import Path
def main():
    parser=argparse.ArgumentParser()
    for name in ('instance','families','output'):parser.add_argument(name,type=Path)
    a=parser.parse_args()
    raw=a.instance.read_bytes()
    if hashlib.sha256(raw).hexdigest()!='fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7':raise ValueError('wrong native catalogue')
    payload=a.families.read_bytes()
    if hashlib.sha256(payload).hexdigest()!='42093e4e206792c1c2b0797fc6a3e2db2e224f7578a93ace2763a5edd15efe36':raise ValueError('wrong companion export')
    it=iter(map(int,payload.split()));nf=next(it);families=[]
    for _ in range(nf):
        k=next(it);families.append((k,{next(it) for _ in range(next(it))}))
    fixedLong=[next(it) for _ in range(next(it))]
    rows=raw.decode().splitlines();axes=list(map(int,rows[0].split()))
    fx=list(map(int,rows[1].split()));anchor=set(fx[1:]);marked=[]
    for line in rows[3:3+int(rows[2])]:
        h,q,m,*cols=map(int,line.split());marked.append((h,q,m,{x for i,x in enumerate(cols) if q>>i&1}))
    h,q,m,donor=marked[9068];assert (h,q,m)==(105163,2566,2101248)
    fixed=anchor|donor
    survivors=[];rejected=[];lost=[];n=next(it);total=0
    for _ in range(n):
        i,h,q,opts=(next(it) for _ in range(4))
        ph,pq,mask,S=marked[i];assert (h,q)==(ph,pq)
        local=0
        for _ in range(opts):
            long=[next(it) for _ in range(3)];total+=1
            # A short from the row with a required original long, or a short from
            # the marked/fixed union with a proposed local long, is jointly necessary.
            hits=sorted({(axes[s],families[f][0]) for s in S for f in fixedLong if s in families[f][1]} |
                        {(axes[s],families[f][0]) for s in fixed|S for f in long if s in families[f][1]})
            if hits:rejected.append({'mark':[h,q],'long_keys':[families[f][0] for f in long],'bare_short_long_conflicts':hits})
            else:local+=1
        if local:survivors.append((h,q,local))
        else:lost.append([h,q])
    assert next(it,None) is None
    out={'scope':'sample 323 D112=1637, all five fixed shorts and mandatory native donor 105163/2566',
         'bare_pair_ledger':'3cd0dfea54681c2c01386f7f1028967aa4256446','fixed_short_coordinates':sorted(axes[s] for s in fixed),
         'compulsory_original_long_keys':[families[f][0] for f in fixedLong],'prior_individual_markings':n,'prior_signed_options':total,
         'rejected_options':rejected,'newly_impossible_marks':lost,'remaining_individual_markings':len(survivors),
         'remaining_individual_options':sum(n for h,q,n in survivors),'raw_family_sha256':hashlib.sha256(payload).hexdigest(),
         'instance_sha256':hashlib.sha256(raw).hexdigest()}
    a.output.write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
    print(len(rejected),lost,out['remaining_individual_markings'],out['remaining_individual_options'])
if __name__=='__main__':main()
