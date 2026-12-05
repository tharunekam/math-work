"""Build a finite forbidden partial Steiner system and replay it without coordinates."""
import argparse
from itertools import combinations
import json
from pathlib import Path

# Point labels here are ternary six-vectors in big-endian digit order.
ORBITS = [[0,1,2],[0,27,244],[0,28,619],[0,29,81],[0,39,405],[0,41,189],[0,82,245],[0,94,59],[0,117,8],[0,243,618],[0,418,476],[0,484,500],[0,485,236]]
USED = [[1,0],[27,271],[28,647],[29,110],[39,444],[41,230],[81,110],[82,324],[94,150],[117,125],[135,230],[243,132],[245,324],[298,271],[418,639],[484,216],[485,367]]
A, B, C, BRIDGE, COMMON, SMALL_SEED, SMALL = [[0,39,243],[608,618,580],[255,284,363],[618,580,255],[39,618,434],[0,1,429],[0,1,2,429,430,431,579,580,581]]

def demand(ok, message):
    if not ok:
        raise ValueError(message)

def add(x,y):
    z = 0
    for i in range(6):
        z += 3**i * ((x%3 + y%3) % 3)
        x, y = x//3, y//3
    return z

def neg(x):
    return add(x,x)

def sub(x,y):
    return add(x,neg(y))

def proj(x):
    return min(x,neg(x))

def saturate(seed, third, cap=28):
    pts = list(dict.fromkeys(seed))
    joins = []
    for j,y in enumerate(pts):
        for x in pts[:j]:
            z = third(x,y)
            if z is not None and z not in pts:
                pts.append(z)
                joins.append([x,y,z])
                if len(pts) >= cap:
                    return pts, joins
    return pts, joins

def nonlinear(tri, third):
    for i,j in combinations(range(3),2):
        x,y = tri[i],tri[j]
        z = third(x,y)
        if z is not None and z != tri[3-i-j]:
            return [x,y,z]
    raise ValueError(f"Missing noncollinearity witness for {tri}")

def build():
    prescribed = {}
    for line in ORBITS:
        t = add(line[0],add(line[1],line[2]))
        for x,y in combinations(line,2):
            d = proj(sub(x,y))
            demand(prescribed.setdefault(d,t) == t, "Incompatible source orbits")
    given = dict(USED)
    demand(all(prescribed.get(d) == t for d,t in USED), "Input orbit does not force defect")
    def third(x,y):
        t = given.get(proj(sub(x,y)))
        return None if t is None else sub(t,add(x,y))
    lines = [nonlinear(seed,third) for seed in (A,B,C,BRIDGE)]
    for seed in (A,B):
        pts, joins = saturate(seed,third)
        demand(set(COMMON) <= set(pts), "Missing common triple")
        lines.extend(joins)
    z,jz = saturate(C,third)
    u,ju = saturate(A+B,third)
    demand(set(BRIDGE) <= set(z) & set(u), "Missing noncollinear bridge")
    w,jw = saturate(u+z,third)
    demand(len(w) >= 28, "Joint plane remains within 27")
    lines += jz+ju+jw
    assumed, implications = set(), []
    for offset in range(3**6):
        def move(seq):
            return [add(x,offset) for x in seq]
        if not set(move(COMMON)) <= set(SMALL):
            continue
        for line in lines:
            assumed.add(tuple(sorted(move(line))))
        implications.append(dict(zip(("a","b","c","bridge","common"),
                                     (move(t) for t in (A,B,C,BRIDGE,COMMON)))))
    demand(len(implications) == 9, "Missing translated line")
    for x,y in combinations(SMALL,2):
        if proj(sub(x,y)) == 1:
            assumed.add(tuple(sorted((x,y,third(x,y)))))
    points = set(SMALL)
    for tr in assumed:
        points.update(tr)
    for record in implications:
        for tri in record.values():
            points.update(tri)
    return {"points":sorted(points),"given_lines":[list(t) for t in sorted(assumed)],
            "plane_intersections":implications,"small":SMALL,"small_seed":SMALL_SEED}

def verify(pattern):
    # This verifier treats labels only as names. It assumes unique three-point
    # lines and a common noncollinear hull size m. The certificate excludes 9 < m < 189.
    points = set(pattern["points"])
    table = {}
    def attach(tri):
        demand(len(tri)==3 and len(set(tri))==3 and set(tri)<=points, "Bad line")
        for i,j in combinations(range(3),2):
            key = tuple(sorted((tri[i],tri[j])))
            demand(table.setdefault(key,tri[3-i-j]) == tri[3-i-j], "Two lines on one pair")
    for tri in pattern["given_lines"]:
        attach(tri)
    def third(x,y):
        return table.get(tuple(sorted((x,y))))
    inferred, checks = [], []
    for row in pattern["plane_intersections"]:
        a,b,c,h,s = (row[k] for k in ("a","b","c","bridge","common"))
        for tri in (a,b,c,h):
            demand(len(set(tri)) == 3, "Repeated point in triangle")
            nonlinear(tri,third)
        # Use the complete given closure, without inserting earlier inferred lines.
        x = saturate(a,third,len(points)+1)[0]
        y = saturate(b,third,len(points)+1)[0]
        z = saturate(c,third,len(points)+1)[0]
        u = saturate(a+b,third,len(points)+1)[0]
        demand(set(s)<=set(x)&set(y), "Common triple is not proved")
        demand(set(h)<=set(z)&set(u), "Bridge not in both planes")
        w = saturate(u+z,third,len(points)+1)[0]
        demand(len(w)>=189, "Joint hull below the stated 189-point bound")
        checks.append(len(w))
        inferred.append(s)
    for tri in inferred:
        attach(tri)
    small = set(pattern["small"])
    seed = pattern["small_seed"]
    demand(len(small)==9 and set(seed)<=small, "Bad small set")
    nonlinear(seed,third)
    for x,y in combinations(small,2):
        demand(third(x,y) in small,"Missing closed-subsystem pair")
    return {"points":len(points),"prescribed_lines":len(pattern["given_lines"]),
            "derived_lines":len(inferred),"joint_hull_sizes_lower_bounds":checks,
            "closed_noncollinear_points":len(small),"checked_internal_pairs":36,
            "excluded_uniform_hull_sizes_inclusive":[10, min(checks)-1]}

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--read",type=Path,help="Check only the supplied incidence diagram")
    p.add_argument("--write",type=Path,help="Write the incidence diagram as JSON")
    args = p.parse_args()
    pattern = json.loads(args.read.read_text()) if args.read else build()
    stats = verify(pattern)
    if args.write:
        args.write.write_text(json.dumps(pattern,separators=(",",":"))+"\n")
    print(json.dumps(stats,sort_keys=True))
