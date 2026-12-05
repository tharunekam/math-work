"""Independently verify P1 conditional line equations certified by a distinct translated fragment."""
import argparse,json,sys
from pathlib import Path
from hashlib import sha256

def need(x,m):
    if not x:raise ValueError(m)
def read(f):return json.loads(f.read_bytes())
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('canonical','geometry','fragments','initial','outside','results','output'):p.add_argument('--'+k,type=Path,required=True)
    a=p.parse_args();sys.path.insert(0,str(a.geometry.resolve()))
    from verify_wide import source_table,add,sub,rep,neg
    base=source_table(a.canonical,323);F=read(a.fragments);R=read(a.initial);out=set(read(a.outside)['excluded_points'])
    need(len(F)==3481 and len(R)==1677 and len(out)==502,'Wrong source domain')
    cases=read(a.results)['records_with_inferred_defects'];indexed={r['point']:r for r in R};rules={}
    for z in cases:
        key=z['point'];S=set(indexed[key]['points']);D=dict(base)
        for kind,*arg in z['actions']:
            if kind=='join':
                x,y,w=arg;need(x in S and y in S and x!=y and sub(x,y)in D and D[sub(x,y)]==add(x,add(y,w)) and w not in S,'Invalid propagated third point');S.add(w)
            elif kind=='line':
                k,v,triple,why=arg;copy={add(q,v)for q in F[k][1]}
                need(set(triple)<=copy&S and len(set(triple))==3,'Triple not in the two certified fragments')
                if why[0]=='known-outside':need(why[1]in copy&out,'No outside point in the second fragment')
                else:need(why[0]=='union-over-27' and len(S|copy)>27,'No physical proof of distinctness')
                x,y,w=triple;s=add(x,add(y,w))
                for d in {sub(x,y),sub(y,w),sub(w,x)}:
                    for u in (d,neg(d)):need(D.setdefault(u,s)==s,'Unexpected inconsistent conditional value')
            else:raise ValueError('Unknown trace action')
        extra=sorted([d,s]for d,s in D.items()if rep(d)==d and d not in base)
        need(extra==z['added_signed_projective_directions'] and S==set(z['final_points']),'Physical signed-table replay differs')
        rules[key]=extra
    a.output.write_text(json.dumps({'sample':323,'plane':1,'verified_conditional_signed_hypotheses':rules,'source_outside_points':len(out),'source_physical_fragments':len(F),'source_result_sha256':sha256(a.results.read_bytes()).hexdigest()},sort_keys=True,separators=(',',':'))+'\n')
    print('Checked',len(rules),'conditional implications')
if __name__=='__main__':main()
