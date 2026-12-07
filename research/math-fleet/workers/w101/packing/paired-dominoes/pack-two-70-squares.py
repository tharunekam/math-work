"""Pack the first 24 different dominoes into two 70-squares, or reproduce one 34-square."""
import json
import os
from pathlib import Path

from ortools.sat.python import cp_model

OUT = Path("results/native")
PERIOD = 4


def residue_count(start, length, residue):
    first = (residue - start) % PERIOD
    return max(0, (length + PERIOD - 1 - first) // PERIOD)


def check(boards, side, inventory):
    actual = []
    for board in boards:
        paint = bytearray(side * side)
        for k, x, y, w, h in board:
            if min(x, y) < 0 or x + w > side or y + h > side or sorted((w, h)) != [k, 2*k]:
                raise ValueError("invalid rectangle")
            actual.append(k)
            for row in range(y, y+h):
                start = row*side + x
                if any(paint[start:start+w]):
                    raise ValueError("tiles overlap")
                paint[start:start+w] = bytes([1])*w
        if not all(paint):
            raise ValueError("square is not covered")
    if sorted(actual) != sorted(inventory):
        raise ValueError("wrong labels")


def solve(labels, side, count, seconds, hints=()):
    if 2*sum(k*k for k in labels) != count*side*side:
        raise ValueError("inconsistent area")
    model = cp_model.CpModel()
    intervals, loads = [[], []], [[], []]
    areas = []
    moments = [[[] for _ in range(PERIOD**2)] for _ in range(count)]
    bias = [[0]*PERIOD**2 for _ in range(count)]
    records = []
    for k in labels:
        group = model.new_int_var(0, count-1, f"group{k}")
        x = model.new_int_var(0, side-k, f"x{k}")
        y = model.new_int_var(0, side-k, f"y{k}")
        rot = model.new_bool_var(f"wide{k}")
        w, h = k + k*rot, 2*k - k*rot
        model.add(x+w <= side)
        model.add(y+h <= side)
        absolute = model.new_int_var(0, count*side-k, f"globalX{k}")
        model.add(absolute == group*side+x)
        for j,(v,dim,other,limit) in enumerate(((absolute,w,h,count*side),(y,h,w,side))):
            end = model.new_int_var(k, limit, f"end{j}_{k}")
            intervals[j].append(model.new_interval_var(v, dim, end, f"rect{j}_{k}"))
            loads[j].append(other)
        xr = model.new_int_var(0, PERIOD-1, f"xres{k}")
        yr = model.new_int_var(0, PERIOD-1, f"yres{k}")
        model.add_modulo_equality(xr,x,PERIOD)
        model.add_modulo_equality(yr,y,PERIOD)
        states = [(g,r,i,j) for g in range(count) for r in (0,1)
                  for i in range(PERIOD) for j in range(PERIOD)]
        flags = [model.new_bool_var(f"s{k}_{g}{r}{i}{j}") for g,r,i,j in states]
        model.add_exactly_one(flags)
        for idx,var in enumerate((group,rot,xr,yr)):
            model.add(var == sum(st[idx]*f for st,f in zip(states,flags) if st[idx]))
        for g in range(count):
            for a in range(PERIOD):
                for b in range(PERIOD):
                    q = PERIOD*a+b
                    coefficients = [
                        residue_count(i,k*(1+r),a)*residue_count(j,k*(2-r),b) if group_id==g else 0
                        for group_id,r,i,j in states
                    ]
                    offset = min(coefficients)
                    bias[g][q] += offset
                    moments[g][q].extend((v-offset)*f for v,f in zip(coefficients,flags) if v!=offset)
        areas.append(2*k*k*group)
        records.append((k,group,x,y,rot))
    model.add_no_overlap_2d(*intervals)
    model.add_cumulative(intervals[0],loads[0],side)
    model.add_cumulative(intervals[1],loads[1],count*side)
    if count==2:
        model.add(sum(areas)==side*side)
    for g in range(count):
        for a in range(PERIOD):
            for b in range(PERIOD):
                q=PERIOD*a+b
                model.add(sum(moments[g][q])+bias[g][q] ==
                          residue_count(0,side,a)*residue_count(0,side,b))
    k,g,x,y,r=max(records,key=lambda row: row[0])
    model.add(g==0)
    model.add(r==1)
    model.add(2*x+2*k <= side)
    model.add(2*y+k <= side)
    # The verified positive control already has this symmetry.
    hint={row[0]:row for row in hints}
    for k,g,x,y,r in records:
        if k in hint:
            _,X,Y,W,H=hint[k]
            for v,val in ((g,0),(x,X),(y,Y),(r,int(W>H))):
                model.add_hint(v,val)
    issue=model.validate()
    if issue:
        raise ValueError(issue)
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=4
    solver.parameters.random_seed=100531
    status=solver.solve(model)
    result={"labels":labels,"side":side,"boards":count,"status":solver.status_name(status),
            "seconds":solver.wall_time,"branches":solver.num_branches,"conflicts":solver.num_conflicts,
            "response":solver.response_stats()}
    witness=None
    if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        witness=[[] for _ in range(count)]
        for k,g,x,y,r in records:
            wide=solver.value(r)
            witness[solver.value(g)].append([k,solver.value(x),solver.value(y),k*(1+wide),k*(2-wide)])
        check(witness,side,labels)
    return result,witness


if __name__ == "__main__":
    OUT.mkdir(parents=True,exist_ok=True)
    source=Path(__file__).with_name("three-square-inventories.json")
    control=json.loads(source.read_text())["certificates"][0]["dominoes"]
    report,board=solve([row[0] for row in control],34,1,90,control)
    if board is None:
        raise RuntimeError(f"positive control failed: {report}")
    answer,boards=solve(list(range(1,25)),70,2,1800)
    if boards is not None:
        (OUT/"domino-boards.json").write_text(json.dumps(boards)+"\n")
    meta={"control":report,"positive":board,"target":answer,"source":os.environ.get("GITHUB_SHA")}
    (OUT/"paired-results.json").write_text(json.dumps(meta,indent=2)+"\n")
    print(json.dumps(meta))
