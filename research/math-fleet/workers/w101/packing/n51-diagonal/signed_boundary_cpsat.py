"""Find coordinates for a fixed square inventory using the surviving four edge tables."""
import argparse
import base64
import gzip
import hashlib
import json
import struct
from pathlib import Path

import ortools
from ortools.sat.python import cp_model


def edge_rows(table, labels):
    raw = gzip.decompress(base64.b64decode(table["base64_gzip"]))
    if hashlib.sha256(raw).hexdigest() != table["sha256"] or len(raw) != 16 * table["count"]:
        raise ValueError("corrupt boundary table")
    return [[0 if not (bits >> i & 1) else 1 + (flips >> i & 1) for i in range(len(labels))]
            for bits, flips in struct.iter_unpack("<QQ", raw)]


def verify(side, labels, tiles):
    if sorted(t[0] for t in tiles) != labels:
        raise ValueError("wrong indexed pieces")
    cells = bytearray(side * side)
    for k, x, y, w, h in tiles:
        if sorted((w,h)) != [k,k+1] or min(x,y)<0 or x+w>side or y+h>side:
            raise ValueError("rectangle out of bounds")
        for row in range(y,y+h):
            start = row*side+x
            if any(cells[start:start+w]):
                raise ValueError("rectangle overlap")
            cells[start:start+w] = bytes([1])*w
    if not all(cells):
        raise ValueError("unfilled lattice cell")


def solve(side, ks, horizontal, vertical, seconds, workers, seed, hint=None):
    if not horizontal or not vertical or sum(k*(k+1) for k in ks)!=side*side:
        raise ValueError("inconsistent instance")
    model=cp_model.CpModel()
    xs=[];ys=[];xe=[];ye=[];width=[];height=[];turns=[];xi=[];yi=[]
    cx=[];cy=[];boundary=[[] for _ in range(4)]
    for k in ks:
        x=model.new_int_var(0,side-k,f"x_{k}")
        y=model.new_int_var(0,side-k,f"y_{k}")
        ex=model.new_int_var(k,side,f"right_{k}")
        ey=model.new_int_var(k,side,f"top_{k}")
        rot=model.new_bool_var(f"rotated_{k}")
        w=model.new_int_var(k,k+1,f"width_{k}")
        h=model.new_int_var(k,k+1,f"height_{k}")
        model.add(w==k+rot); model.add(h==k+1-rot)
        xi.append(model.new_interval_var(x,w,ex,f"xi_{k}"))
        yi.append(model.new_interval_var(y,h,ey,f"yi_{k}"))
        xs.append(x);ys.append(y);xe.append(ex);ye.append(ey)
        width.append(w);height.append(h);turns.append(rot)
        for i,(coord,value) in enumerate(((y,0),(ey,side),(x,0),(ex,side))):
            contact=model.new_bool_var(f"edge_{i}_{k}")
            model.add(coord==value).only_enforce_if(contact)
            model.add(coord!=value).only_enforce_if(~contact)
            state=model.new_int_var(0,2,f"state_{i}_{k}")
            model.add(state==0).only_enforce_if(~contact)
            model.add(state==(1+rot if i<2 else 2-rot)).only_enforce_if(contact)
            boundary[i].append(state)
        px=model.new_bool_var(f"x_parity_{k}")
        py=model.new_bool_var(f"y_parity_{k}")
        model.add_modulo_equality(px,x,2); model.add_modulo_equality(py,y,2)
        q=(k+1)//2
        dx=model.new_int_var(-q,q,f"stripe_x_{k}")
        dy=model.new_int_var(-q,q,f"stripe_y_{k}")
        alternatives=[]
        for rr in (0,1):
            for sx in (0,1):
                for sy in (0,1):
                    along_x=(k+rr)%2
                    alternatives.append((rr,sx,sy,(1-2*sx)*q*along_x,(1-2*sy)*q*(1-along_x)))
        model.add_allowed_assignments([rot,px,py,dx,dy],alternatives)
        cx.append(dx);cy.append(dy)
    if side%2: raise ValueError("expected an even square")
    model.add(sum(cx)==0);model.add(sum(cy)==0)
    model.add(turns[-1]==0)
    model.add(2*xs[-1]+width[-1]<=side)
    model.add(2*ys[-1]+height[-1]<=side)
    model.add_no_overlap_2d(xi,yi)
    model.add_cumulative(xi,height,side);model.add_cumulative(yi,width,side)
    for i,rows in enumerate((horizontal,horizontal,vertical,vertical)):
        active=[]
        for j in range(len(ks)):
            values={row[j] for row in rows}
            if len(values)==1:model.add(boundary[i][j]==next(iter(values)))
            else:active.append(j)
        if active:
            model.add_allowed_assignments([boundary[i][j] for j in active],
                                          [tuple(row[j] for j in active) for row in rows])
    # Every sampled unit cut is full. These equalities are consequences of the audited area.
    for direction,(starts,ends,demand) in enumerate(((xs,xe,height),(ys,ye,width))):
        for point in sorted({side//4, side//2, 3*side//4}):
            widths_at=[]
            for j,k in enumerate(ks):
                before=model.new_bool_var(f"started_{direction}_{point}_{k}")
                after=model.new_bool_var(f"still_{direction}_{point}_{k}")
                model.add(starts[j]<=point).only_enforce_if(before)
                model.add(starts[j]>point).only_enforce_if(~before)
                model.add(ends[j]>point).only_enforce_if(after)
                model.add(ends[j]<=point).only_enforce_if(~after)
                on_cut=model.new_bool_var(f"at_cut_{direction}_{point}_{k}")
                model.add_bool_and([before,after]).only_enforce_if(on_cut)
                model.add_bool_or([~before,~after,on_cut])
                contribution=model.new_int_var(0,k+1,f"cut_size_{direction}_{point}_{k}")
                model.add(contribution==demand[j]).only_enforce_if(on_cut)
                model.add(contribution==0).only_enforce_if(~on_cut)
                widths_at.append(contribution)
            model.add(sum(widths_at)==side)
    if hint:
        for j,t in enumerate(hint):
            _,x,y,w,h=t
            model.add_hint(xs[j],x);model.add_hint(ys[j],y);model.add_hint(turns[j],w-ks[j])
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=workers
    solver.parameters.random_seed=seed
    status=solver.solve(model)
    result={"status":solver.status_name(status),"solver_version":ortools.__version__,
            "wall_time":solver.wall_time,"branches":solver.num_branches,
            "seed":seed,"workers":workers,"seconds":seconds}
    if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        result["tiles"]=[[k,solver.value(xs[j]),solver.value(ys[j]),solver.value(width[j]),
                          solver.value(height[j])] for j,k in enumerate(ks)]
        verify(side,ks,result["tiles"])
    elif status==cp_model.MODEL_INVALID:
        raise ValueError(solver.response_stats())
    return result


def known_rows(side,tiles):
    tiles=sorted(tiles)
    if tiles[-1][3]!=tiles[-1][0]:
        tiles=[[k,y,x,h,w] for k,x,y,w,h in tiles]
    _,x,y,w,h=tiles[-1]
    if 2*x+w>side:tiles=[[k,side-x-w,y,w,h] for k,x,y,w,h in tiles]
    if 2*y+h>side:tiles=[[k,x,side-y-h,w,h] for k,x,y,w,h in tiles]
    rows=[]
    for i in range(4):
        edge=[]
        for k,x,y,w,h in tiles:
            contact=[y==0,y+h==side,x==0,x+w==side][i]
            edge.append(0 if not contact else 1+int((w if i<2 else h)!=k))
        rows.append(edge)
    return tiles,rows


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("tables",type=Path);p.add_argument("--seconds",type=int,default=600)
    p.add_argument("--workers",type=int,default=1);p.add_argument("--seed",type=int,default=44531)
    p.add_argument("--control",type=Path)
    args=p.parse_args()
    if args.control:
        control=json.loads(args.control.read_text())[0]
        tiles,rows=known_rows(control["side"],control["tiles"])
        result=solve(control["side"],[t[0] for t in tiles],rows[:2],rows[2:],
                     args.seconds,args.workers,args.seed,tiles)
        if "tiles" not in result:raise ValueError(result)
    else:
        data=json.loads(args.tables.read_text());ks=data["labels"]
        result=solve(data["side"],ks,edge_rows(data["horizontal"],ks),
                     edge_rows(data["vertical"],ks),args.seconds,args.workers,args.seed)
    print(json.dumps(result),flush=True)
