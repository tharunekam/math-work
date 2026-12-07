"""Search one- and two-region donor exchanges on the four new 126-square geometries."""
import json
import sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
PRIOR=HERE.parent/"r121"
sys.path.insert(0,str(PRIOR))
from atlas_residual_region_price import region_tables
from balance import check_box


def guillotine_index(side):
    from collections import defaultdict
    queue=[]
    byspan=defaultdict(list)
    seen=set()
    def add(mask,w,h,i=-1,j=-1,common=0):
        a,b=sorted((w,h))
        if b>side or (a,mask) in seen:
            return
        seen.add((a,mask))
        queue.append((mask,a,b,i,j,common))
    for k in range(1,52):
        add(1<<(k-1),k,k+1)
    for i,(mask,w,h,_,_,_) in enumerate(queue):
        orientations=[(w,h)] if w==h else [(w,h),(h,w)]
        for common,width in orientations:
            for j,other in byspan[common]:
                if width+other<=side:
                    partner=queue[j][0]
                    if not mask&partner:
                        add(mask|partner,common,width+other,i,j,common)
        for common,width in orientations:
            byspan[common].append((i,width))
    return queue


def materialize(queue,i,x,y,w,h):
    mask,short,long,left,right,common=queue[i]
    assert sorted((w,h))==[short,long]
    if left<0:return [(mask.bit_length(),x,y,w,h)]
    _,a,b,*_=queue[left]
    span=b if a==common else a
    if h==common:
        return materialize(queue,left,x,y,span,h)+materialize(queue,right,x+span,y,w-span,h)
    return materialize(queue,left,x,y,w,span)+materialize(queue,right,x,y+span,w,h-span)


def exchanges(initial,prior):
    from collections import defaultdict
    _,contexts=region_tables(initial)
    keys={key for rows in contexts.values() for _,key,*_ in rows}
    donors=defaultdict(dict)
    queue=guillotine_index(126)
    for i,(mask,w,h,*_) in enumerate(queue):
        if (w,h) in keys:
            donors[w,h][mask]=materialize(queue,i,0,0,w,h)
    for board,(side,tiles) in prior.items():
        sub,_=region_tables({board:(side,tiles)})
        for key,items in sub.items():
            if key in keys:donors[key].update(items)
        if (side,side) in keys:donors[side,side][board]=tiles
    fresh={}
    joins=0
    def patch(key,donor,x,y,t):
        if t:return [(k,x+v,y+u,h,w) for k,u,v,w,h in donors[key][donor]]
        return [(k,x+u,y+v,w,h) for k,u,v,w,h in donors[key][donor]]
    for board,(side,tiles) in initial.items():
        rows=contexts[board]
        for i,(removed,key,x,y,t) in enumerate(rows):
            rest=board^removed
            for donor in donors[key]:
                if donor==removed or donor&rest:continue
                output=rest|donor
                if output in initial or output in fresh:continue
                geometry=[r for r in tiles if rest & (1<<(r[0]-1))]+patch(key,donor,x,y,t)
                check_box(side,side,geometry)
                fresh[output]=(side,geometry)
            for rem2,key2,u,v,t2 in rows[i+1:]:
                if removed&rem2:continue
                fixed=rest^rem2
                for da in donors[key]:
                    if da==removed or da&fixed:continue
                    for db in donors[key2]:
                        if db==rem2 or db&(fixed|da):continue
                        joins+=1
                        output=fixed|da|db
                        if output in initial or output in fresh:continue
                        geometry=[r for r in tiles if fixed & (1<<(r[0]-1))]
                        geometry+=patch(key,da,x,y,t)+patch(key2,db,u,v,t2)
                        check_box(side,side,geometry)
                        assert len(geometry)==output.bit_count()
                        fresh[output]=(side,geometry)
    return fresh,dict(guillotine_count=len(queue),prior_boards=len(prior),region_types=len(keys),
                       donor_options=sum(map(len,donors.values())),replaced_pair_options=joins)


def previous(read):
    import base64,gzip,hashlib,json
    names=("atlas_residual_windmill_1194.json","atlas_residual_rectangle_closure_243.json",
           "atlas_residual_n51_eight_126.json","atlas_residual_spliced_143.json")
    result={}
    for filename in names:
        obj=json.loads(read(filename))
        if "boards" in obj:rows=obj["boards"]
        else:
            encoded=next(v for k,v in obj.items() if isinstance(v,str) and v.startswith("H4sI"))
            packed=base64.b64decode(encoded)
            assert hashlib.sha256(packed).hexdigest()==(obj.get("gzip_sha256") or obj["sha256_gzip"])
            rows=[json.loads(line) for line in gzip.decompress(packed).splitlines()]
        for mask,side,tiles in rows:
            mask=int(mask)
            if mask.bit_length()>51:continue
            assert mask==sum(1<<(k-1) for k,*_ in tiles) and len(tiles)==mask.bit_count()
            check_box(side,side,tiles)
            result[mask]=(side,tiles)
    return result


if __name__=="__main__":
    obj=json.loads((HERE/"fixed-region-complete.json").read_bytes())
    seed={int(r["square_mask"],16):(126,r["placements"]) for r in obj["witnesses"]}
    old=previous(lambda name:(PRIOR/name).read_bytes())
    new,stats=exchanges(seed,old)
    print(json.dumps(dict(stats=stats,new={hex(m):g for m,(_,g) in new.items()}),indent=2))
