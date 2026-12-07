"""Search the 38-oblong square left by the two recorded exact square packings."""
import json
import os
from pathlib import Path
from ortools.sat.python import cp_model

HERE=Path(__file__).resolve().parent

def validate(rows,side,keys):
    if sorted(row[0] for row in rows)!=sorted(keys):
        raise ValueError("inventory mismatch")
    cells=bytearray(side*side)
    for k,x,y,w,h in rows:
        if sorted((w,h))!=[k,k+1] or min(x,y)<0 or x+w>side or y+h>side:
            raise ValueError("tile outside square")
        for j in range(y,y+h):
            begin=j*side+x
            if any(cells[begin:begin+w]):
                raise ValueError("intersecting tiles")
            cells[begin:begin+w]=bytes([1])*w
    if not all(cells):
        raise ValueError("incomplete square")

def normalize(rows,side):
    rows=[row[:] for row in rows]
    leader=max(rows,key=lambda t:t[0])
    if leader[3]>leader[4]:
        rows=[[k,y,x,h,w] for k,x,y,w,h in rows]
    big=max(rows,key=lambda t:t[0])
    xmax=max(x+w for k,x,y,w,h in rows)
    ymax=max(y+h for k,x,y,w,h in rows)
    flip_x=2*big[1]+big[3]>xmax
    flip_y=2*big[2]+big[4]>ymax
    return [[k,max(0,min(side-w,xmax-x-w if flip_x else x)),
               max(0,min(side-h,ymax-y-h if flip_y else y)),w,h] for k,x,y,w,h in rows]

def solve(rows,side,seconds,workers,radius=None):
    rows=normalize(rows,side)
    model=cp_model.CpModel()
    intervals=[[],[]]
    demands=[[],[]]
    border=[[],[],[],[]]
    corners=[[],[],[],[]]
    pieces=[]
    for k,X,Y,W,H in sorted(rows):
        x=model.new_int_var(0,side-k,f"x{k}")
        y=model.new_int_var(0,side-k,f"y{k}")
        r=model.new_bool_var(f"r{k}")
        w,h=k+r,k+1-r
        right=model.new_int_var(k,side,f"right{k}")
        top=model.new_int_var(k,side,f"top{k}")
        for j,(start,end,length,demand) in enumerate(((x,right,w,h),(y,top,h,w))):
            intervals[j].append(model.new_interval_var(start,length,end,f"i{j}_{k}"))
            demands[j].append(demand)
        touch=[]
        for j,(coordinate,edge,length) in enumerate(((x,0,h),(right,side,h),(y,0,w),(top,side,w))):
            active=model.new_bool_var(f"edge{j}_{k}")
            model.add(coordinate==edge).only_enforce_if(active)
            model.add(coordinate!=edge).only_enforce_if(~active)
            amount=model.new_int_var(0,k+1,f"span{j}_{k}")
            model.add(amount==length).only_enforce_if(active)
            model.add(amount==0).only_enforce_if(~active)
            border[j].append(amount)
            touch.append(active)
        for j,(a,b) in enumerate(((0,2),(0,3),(1,2),(1,3))):
            cell=model.new_bool_var(f"corner{j}_{k}")
            model.add(cell<=touch[a])
            model.add(cell<=touch[b])
            model.add(cell>=touch[a]+touch[b]-1)
            corners[j].append(cell)
        if radius is not None:
            model.add_linear_constraint(x,max(0,X-radius),min(side-k,X+radius))
            model.add_linear_constraint(y,max(0,Y-radius),min(side-k,Y+radius))
        model.add_hint(x,X)
        model.add_hint(y,Y)
        model.add_hint(r,W-k)
        pieces.append((k,x,y,r))
    model.add_no_overlap_2d(*intervals)
    for j in range(2):
        model.add_cumulative(intervals[j],demands[j],side)
    for line,points in zip(border,corners):
        model.add(sum(line)==side)
        model.add_exactly_one(points)
    # Transposition fixes the longest label's orientation. Independent
    # horizontal and vertical reflections put its center in this quadrant.
    k,x,y,r=pieces[-1]
    model.add(r==0)
    model.add(2*x+k<=side)
    model.add(2*y+k+1<=side)
    if model.validate():
        raise ValueError(model.validate())
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=workers
    solver.parameters.random_seed=101
    status=solver.solve(model)
    result={"side":side,"radius":radius,"secondsLimit":seconds,"workers":workers,
            "status":solver.status_name(status),"branches":solver.num_branches,
            "conflicts":solver.num_conflicts,"wallSeconds":solver.wall_time}
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        board=[]
        for k,x,y,r in pieces:
            v=solver.value(r)
            board.append([k,solver.value(x),solver.value(y),k+v,k+1-v])
        validate(board,side,[p[0] for p in pieces])
        result["board"]=board
    print(json.dumps(result),flush=True)
    return result

if __name__=="__main__":
    out=Path(os.environ["GITHUB_WORKSPACE"])/"results"/"native"
    out.mkdir(parents=True,exist_ok=True)
    positive=[[9,0,0,9,10],[6,0,10,7,6],[5,7,10,5,6],[4,12,11,4,5],[3,12,8,4,3],[2,9,8,3,2],[7,9,0,7,8]]
    validate(positive,16,[2,3,4,5,6,7,9])
    control=solve(positive,16,30,1)
    assert control.get("board")
    data=json.loads((HERE/"all-100-379-by-378.json").read_text())
    keys=[t[0] for t in data["third"]]
    assert len(keys)==38 and sum(k*(k+1) for k in keys)==376**2
    assert set(keys)|{t[0] for t in data["first"]+data["second"]}==set(range(1,101))
    validate(data["first"],350,[t[0] for t in data["first"]])
    validate(data["second"],282,[t[0] for t in data["second"]])
    reports=[control]
    for radius,seconds in ((75,300),(None,1500)):
        result=solve(data["third"],376,seconds,4,radius)
        reports.append(result)
        (out/"native-results.json").write_text(json.dumps(reports,indent=2)+"\n")
        if "board" in result:
            (out/"three-squares.json").write_text(json.dumps([data["first"],data["second"],result["board"]])+"\n")
            break
