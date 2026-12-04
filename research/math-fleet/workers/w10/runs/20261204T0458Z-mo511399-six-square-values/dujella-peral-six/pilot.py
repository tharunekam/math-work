"""Choose nonduplicate rank-six candidates by exact pair divisibility and branch width."""
from explore import *
def cmp_pool(roots,pts):
    lo,mid,hi=roots;spread=hi-lo
    ext=[x-lo for x in pts if x>hi]
    best=F(0);edges=0
    for a,b in itertools.combinations(ext,2):
        den=math.lcm(a.denominator,b.denominator)
        g=F(math.gcd(int(a*den),int(b*den)),den)
        best=max(best,g/spread);edges+=(g>spread)
    return dict(exterior=len(ext),best_pair_gcd_to_spread=str(best),edges=edges)
if __name__=='__main__':
    nr,rows=compute()
    for row in rows:
        roots=list(map(F,row['roots']));gens=[tuple(map(F,p)) for p in row['generators']]
        pts=set(roots)
        for p in gens:pts.update(z[0] for z in orbit(p,roots) if z)
        row['generators_plus_torsion']=cmp_pool(roots,pts)
    key=lambda r:(-F(r['generators_plus_torsion']['best_pair_gcd_to_spread']),r['primitive_root_spread'])
    selected=sorted(rows,key=key)[:2]
    for row in sorted(rows,key=lambda r:r['primitive_root_spread']):
        if row not in selected:selected.append(row)
        if len(selected)==4:break
    for row in selected:
        roots=list(map(F,row['roots']));gens=[tuple(map(F,p)) for p in row['generators']]
        pts=pool(gens,roots,3,512)
        assert all(square(math.prod(x-r for r in roots)) is not None for x in pts)
        metrics=cmp_pool(roots,pts)
        charts=classify(pts,roots,pts,6)
        if metrics['edges']:
            four=classify(pts,roots,pts,4)
        else:four=[]
        row['expanded']=dict(radius=3,orbit_member_bitcap=512,points=len(pts),points_source_sha256=digest(pts),metrics=metrics,charts=charts,four_charts=four)
        print(row['v'],len(pts),metrics,charts,flush=True)
    out=dict(source='https://dujella.github.io/pdf/DujellaPeralConstruction.pdf',sections='6.4 and 6.5, display (6) and immediately following extra forced coordinate',v_domain='1 <= denominator < numerator <= 10, coprime, deduplicate exact j',rubinstein_rows=nr,root_elkies_t=list(range(2,9)),selection_rule='Largest two original six-plus-torsion exterior pair rational gcd to width ratios, then order by smallest primitive branch spread until four distinct curves',rows=rows)
    (D/'pilot.json.gz').write_bytes(gzip.compress(json.dumps(out,sort_keys=True,separators=(',',':')).encode(),mtime=0))
    print('best input',[(r['v'],r['generators_plus_torsion']) for r in sorted(rows,key=key)[:4]],flush=True)
