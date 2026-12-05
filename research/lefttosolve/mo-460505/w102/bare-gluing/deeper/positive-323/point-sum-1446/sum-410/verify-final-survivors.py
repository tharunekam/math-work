"""Replay the remaining 410 hosts, marked-fragment failures, and a supplemental certified defect forbidden set."""
import argparse,base64,json,sys,zlib
from hashlib import sha256
from pathlib import Path

def req(ok,msg):
    if not ok:raise ValueError(msg)

def load(p):return json.loads(p.read_bytes())

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('canonical','geometry','fragments','cases','marked-results','supplement','output'):p.add_argument('--'+k,type=Path,required=True)
    a=p.parse_args();sys.path.insert(0,str(a.geometry.resolve()))
    from verify_wide import source_table,rep,sub,add
    base=source_table(a.canonical,323);F=load(a.fragments);records=load(a.cases)
    sup=load(a.supplement);bits=zlib.decompress(base64.b64decode(sup['bitmask_zlib_base64']));req(sha256(bits).hexdigest()==sup['bitmask_sha256'],'Supplement digest differs')
    hit=[];live=[];count=0
    for r in records:
        idx=int(r['key'].split('-')[1]);val=load(a.marked_results/(r['key']+'.json'))
        req(val['key']==r['key'] and val['source_sha256']==sha256(a.cases.read_bytes()).hexdigest(),'Wrong point-table source')
        D=dict(base)
        for d,t in r['difference_from_base']:
            req(D.setdefault(d,t)==t,'Clashing assigned signed direction')
        proof=val['proof']
        if proof:
            pts=set(F[proof['fragment']][1])
            for x,y,z in proof['joins']:
                req(x!=y and x in pts and y in pts and z not in pts and D.get(sub(x,y))==add(x,add(y,z)),'Unproved marked pair join');pts.add(z)
            req(proof['terminal']['type']=='oversized' and len(pts)>=28,'Unverified terminal')
            count+=1
        barred=[(d,t)for d,t in D.items()if rep(d)==d and bits[(d*2187+t)//8]&(1<<((d*2187+t)%8))]
        if proof or barred:hit.append({'index':idx,'marked_proof':proof,'supplemental_conflicts':sorted(barred)})
        else:live.append(idx)
    final={'sum':410,'direction':1446,'sample':323,'signed_domain':1120,'prior_unexcluded':len(records),'physical_marked_exclusions':count,
           'fifth_corpus':'03c89e2126b58cc2336e5f20b62cfa66b074dcfa','supplemental_mask_sha256':sup['bitmask_sha256'],
           'verified_rejections':hit,'retained_indices':sorted(live),'ambient_completion_proved':False}
    a.output.write_text(json.dumps(final,sort_keys=True,separators=(',',':'))+'\n');print(count,len(hit),len(live),flush=True)
if __name__=='__main__':main()
