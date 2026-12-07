"""Enumerate simultaneous rectangular exchanges driven by original-label conflicts."""
from collections import defaultdict
from atlas_residual_region_price import region_tables
from balance import check_box


def dependent_exchanges(boards,shapes,contexts,max_slots=3,limit=40000):
    # An individually invalid replacement must relinquish every one of its
    # duplicate labels in another receiver. Branch only over receivers that
    # remove a particular outstanding conflict; the rest of the untouched
    # square never needs to be reconsidered.
    fresh={};capped=False;visits=0
    for board,(side,geometry) in list(boards.items()):
        receivers=contexts[board];by_label=defaultdict(list)
        for i,(old,key,x,y,t) in enumerate(receivers):
            bits=old
            while bits:
                b=bits&-bits;by_label[b].append(i);bits^=b
        def visit(removed,inserted,steps):
            nonlocal capped,visits
            if capped:return
            visits+=1
            unmet=inserted&(board^removed)
            if not unmet:
                m=(board^removed)|inserted
                if m in boards or m in fresh:return
                rest=[z for z in geometry if (board^removed)&(1<<(z[0]-1))]
                for i,donor in steps:
                    _,key,x,y,t=receivers[i]
                    if t:rest.extend((k,x+v,y+u,h,w) for k,u,v,w,h in shapes[key][donor])
                    else:rest.extend((k,x+u,y+v,w,h) for k,u,v,w,h in shapes[key][donor])
                check_box(side,side,rest)
                assert m.bit_count()==len(rest) and sum(1<<(z[0]-1) for z in rest)==m
                fresh[m]=side,rest
                if len(fresh)>=limit:capped=True
                return
            if len(steps)==max_slots:return
            # Any full repair must remove this label in some disjoint receiver.
            need=unmet&-unmet
            for i in by_label[need]:
                old,key,x,y,t=receivers[i]
                if old&removed:continue
                for donor in shapes[key]:
                    if donor&inserted or donor==old:continue
                    visit(removed|old,inserted|donor,steps+[(i,donor)])
                    if capped:return
        for i,(old,key,x,y,t) in enumerate(receivers):
            outside=board^old
            for donor in shapes[key]:
                if donor&outside:
                    visit(old,donor,[(i,donor)])
                    if capped:break
            if capped:break
        if capped:break
    ns,nc=region_tables(fresh)
    for key,g in ns.items():shapes[key].update(g)
    for m,(s,g) in fresh.items():shapes[s,s][m]=g
    contexts.update(nc);boards.update(fresh)
    return fresh,capped,visits
