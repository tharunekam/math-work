"""Close a finite library under coordinate-checked replacement of rectangular regions."""
from collections import defaultdict
from atlas_residual_region_price import region_tables
from balance import check_box


def grow(boards,shapes,contexts,limit=40000):
    # The inventory outside a receiver is unchanged. Disjointness of the
    # donor inventory is necessary and sufficient after the local boundary
    # dimensions match. Store a source triple to materialize each new mask once.
    fresh={};capped=False
    for board,(side,g) in list(boards.items()):
        for removed,key,x,y,transpose in contexts[board]:
            rest=board^removed
            for donor in shapes[key]:
                m=rest|donor
                if rest&donor or m in boards or m in fresh:continue
                if len(fresh)>=limit:capped=True;break
                fresh[m]=(board,removed,key,x,y,transpose,donor)
            if capped:break
        if capped:break
    created={}
    for m,(board,removed,key,x,y,transpose,donor) in fresh.items():
        side,g=boards[board];rest=board^removed
        outside=[t for t in g if rest & (1<<(t[0]-1))]
        if transpose:inside=[(k,x+v,y+u,h,w) for k,u,v,w,h in shapes[key][donor]]
        else:inside=[(k,x+u,y+v,w,h) for k,u,v,w,h in shapes[key][donor]]
        output=outside+inside;check_box(side,side,output)
        assert len(output)==m.bit_count() and sum(1<<(t[0]-1) for t in output)==m
        created[m]=side,output
    new_shapes,new_contexts=region_tables(created)
    for key,d in new_shapes.items():shapes[key].update(d)
    for m,(s,g) in created.items():shapes[s,s][m]=g
    contexts.update(new_contexts);boards.update(created)
    return created,capped


def two_regions(boards,shapes,contexts,weights):
    # Allow a donor to use a label from the second removed region. This reaches
    # simultaneous exchanges that cannot legally be performed one step at a time.
    n=len(weights);prices={}
    def price(m):
        if m not in prices:prices[m]=sum(w for i,w in enumerate(weights) if m&(1<<i))
        return prices[m]
    out={}
    for board,(side,g) in boards.items():
        if board.bit_length()>n:continue
        base=price(board);opts=[]
        for original,key,x,y,t in contexts[board]:
            for donor in shapes[key]:
                if donor==original or donor.bit_length()>n:continue
                opts.append((price(donor)-price(original),original,donor,key,x,y,t))
        opts.sort(key=lambda z:z[0])
        for i,a in enumerate(opts):
            if base+2*a[0]>=0:break
            for b in opts[i+1:]:
                if base+a[0]+b[0]>=0:break
                if a[1]&b[1] or a[2]&b[2]:continue
                rest=board^(a[1]|b[1]);m=rest|a[2]|b[2]
                if rest&(a[2]|b[2]) or m in boards or m in out:continue
                pieces=[z for z in g if rest&(1<<(z[0]-1))]
                for _,orig,donor,key,x,y,t in (a,b):
                    if t:pieces+=[(k,x+v,y+u,h,w) for k,u,v,w,h in shapes[key][donor]]
                    else:pieces+=[(k,x+u,y+v,w,h) for k,u,v,w,h in shapes[key][donor]]
                check_box(side,side,pieces)
                assert m.bit_count()==len(pieces) and sum(1<<(t[0]-1) for t in pieces)==m
                out[m]=side,pieces
    return out
