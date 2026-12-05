"""Independently compare every updated survivor bit against the original Python host enumeration."""
import argparse,base64,hashlib,json,runpy,tempfile,zlib
from collections import Counter
from pathlib import Path

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('pos','canonical','physical','prior_masks','current_masks','frontier','clauses','output'):
        p.add_argument('--'+key,type=Path,required=True)
    a=p.parse_args();g=runpy.run_path(str(a.physical));read,arms,neg,val=g['read'],g['arms'],g['neg'],g['val']
    _,before,_=g['build_files'](a.pos);P=a.pos/'nonvector-plane-1'/'native-pair-census'/'pencil-41';V=2187
    general=g['blob'](read(a.pos/'short-domain'/'general-pair-forbidden-sums.json'));m=bytearray(x|y for x,y in zip(before,general))
    one=read(P/'fragment-intersections.json')['new_excluded']+read(P/'four-vector-planes.json')['added_excluded_values']+[read(P/'rank-seven-1775.json')['conditional_signed_sum'][1]]
    assert len(set(one))==84
    additions=set()
    for t in one:
        for r in arms(41,t):
            cell=V*r+t;additions.add(cell);m[cell//8]|=1<<(cell%8)
    assert hashlib.sha256(m).hexdigest()=='4175352d65ff12fbcff83540ee40b2b02b0832cbd8a4273046a71cd53525d7f8'
    older=read(a.prior_masks)['per_support'];now=read(a.current_masks)['per_support']
    certified={(q['support'],q['signed_id']):q['forced_signed_orbits'] for q in read(a.frontier)['follow']}
    proof=read(a.clauses);clauses=[frozenset(tuple(t)for t in c['required_extra_projective_defects'])for c in proof['clauses']];assert len(clauses)==45
    driver=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'));model=driver['make_base'](323)
    with tempfile.TemporaryDirectory()as tmp:
        fn=Path(tmp)/'base.json';fn.write_text(json.dumps(model));geo,choices=driver['options_after'](fn,[])
    pg=[sum(t*3**(6-h)for h,t in enumerate(v))for v in geo['PG']];metric=Counter();per=[]
    def decode(q):return {k:zlib.decompress(base64.b64decode(v))for k,v in q['bitmaps'].items()}
    for i,opts in sorted(choices.items()):
        h=pg[geo['holes'][i]];u=decode(older[i])['final397544'];expect=decode(now[i]);counts=Counter()
        for j,(_,sh,_,vix,aix) in enumerate(sorted(opts,key=lambda q:q[3:])):
            v,w=pg[vix],pg[aix];short=[pg[k]for k in geo['names'](sh)]
            for k in range(4):
                bit=4*j+k;sid=bit+1;t=neg[w] if k//2 else w;s=neg[v] if k%2 else v
                facts=set([(x,0)for x in short]+[(x,t)for x in arms(h,t)]+[(x,s)for x in arms(w,s)])
                cells={d*V+t for d,t in facts}
                direct=any(val(m,f)for f in cells);currentGeneral=any(val(general,f)for f in cells);pencil=bool(cells&additions)
                one_host_rule=any(c<=facts for c in clauses)
                extra=certified.get((i,sid),[])
                extra_hit=any(val(m,d*V+t)for r,t in extra for d in arms(r,t))
                allfacts=facts|{(d,t)for r,t in extra for d in arms(r,t)}
                after_rule=any(c<=allfacts for c in clauses)
                tier=bool(val(u,bit)) and not direct and not extra_hit
                live=tier and not after_rule
                flags={'raw439344_direct':direct,'raw_new_general':currentGeneral,'raw_new_axis41':pencil,'matches_45_on_direct_facts':one_host_rule,
                    'eligible439344_before_45':tier,'final439344':live,'usable_without_inferred_orbits':live and not extra}
                for key,b in flags.items():
                    if bool(val(expect[key],bit))!=b:raise ValueError((i,sid,key,b))
                    if b:counts[key]+=1
                counts['all']+=1
        per.append(dict(counts));metric.update(counts)
    assert metric['all']==167076 and metric['final439344']==75914 and metric['usable_without_inferred_orbits']==75301
    out={'sample':323,'canonical_base':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce','independent_totals':dict(metric),'per_support':per,
         'compared_mask_sha256':hashlib.sha256(a.current_masks.read_bytes()).hexdigest(),'ambient_solution':False}
    a.output.write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n');print(dict(metric))
if __name__=='__main__':main()
