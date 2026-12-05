"""Generate compressed arithmetic-progression proofs with exact boundary-state certificates."""
import argparse
import json
from pathlib import Path
from make_probe_branch import literal_list

BOARD = (1 << 218) - 1
def mark(s, p, red):
    mirror, twice, evens, odds, blue = s
    if not red:
        return mirror, twice, evens, odds, blue | (1 << p)
    ends = ((mirror << (2*p)) >> 218) | (twice >> p)
    middle = (odds if p%2 else evens) << (p//2 + p%2)
    blue |= (ends | middle) & (BOARD ^ (1 << p))
    half = 1 << (p//2)
    return (mirror | (1 << (218-p)), twice | (1 << (2*p)),
            evens | (0 if p%2 else half), odds | (half if p%2 else 0), blue)

def emit(trace,case,out,size):
    initial = (0, 0, 0, 0, 0)
    for p, v in reversed(trace['pins']):
        initial=mark(initial,p,v)
    data={}
    by_row={}
    def visit(i,s):
        if i in data: raise ValueError("repeated node")
        data[i]=s
        tag,*v=trace["nodes"][i]
        if tag=="branch":
            p,yes,no=v
            visit(yes,mark(s,p,True))
            visit(no,mark(s,p,False))
        else:
            a,d=v[:2]; assert d>0 and a+14*d<218
            mask=sum(1<<(a+j*d) for j in range(15))
            by_row[a,d]=mask
            if tag=="conflict":
                assert mask & s[-1] == mask
            else:
                p,next_id=v[2:]
                assert mask & (s[-1] | (1<<p))==mask
                visit(next_id,mark(s,p,True))
    visit(trace["root"],initial)
    name="AffineCase"+str(case)
    common=name+"Rows"
    namespace="Green14Direct.Finite"+str(case)
    modules=[common]
    row_names={row:"r"+str(i) for i,row in enumerate(sorted(by_row))}
    rows=["import AffineTrace","namespace "+namespace,"set_option maxRecDepth 2000"]
    for (a,d),name_r in row_names.items():
        rows.append(f"def {name_r} : AffineRow := ⟨boardRow {a} {d},{hex(by_row[a,d])},by decide +kernel⟩")
    rows+=["end "+namespace]
    (out/(common+".lean")).write_text("\n".join(rows)+"\n")
    for start in range(0,len(data),size):
        label=name+"B"+str(len(modules)-1)
        lines=["import "+modules[-1],"namespace "+namespace,"set_option maxRecDepth 3000",
               "set_option maxHeartbeats 0", "set_option exponentiation.threshold 1024"]
        for i in range(start,min(len(data),start+size)):
            tag,*v=trace["nodes"][i]
            bits=",".join(hex(n) for n in data[i])
            lines.append(f"def s{i} : AffineMarks := ⟨{bits}⟩")
            if tag=="branch":
                p,yes,no=v; result=f"affineBranch s{i} {p} h{yes} h{no}"
            else:
                row=row_names[v[0],v[1]]
                if tag=="conflict":result=f"affineEmpty s{i} {row} (by decide +kernel)"
                else: result=f"affineForce s{i} {row} {v[2]} (by decide +kernel) h{v[3]}"
            lines.append(f"theorem h{i} : AffineRefutes s{i} := {result}")
        if start+size>=len(data):
            lines+=["def pins : List (Fin 218 × Bool) := "+literal_list(trace['pins']),
                    f"theorem completed : SolvedPins pins := originalAffine pins h{trace['root']}",
                    "#print axioms completed"]
        lines.append("end "+namespace); modules.append(label)
        (out/(label+".lean")).write_text("\n".join(lines)+"\n")
    return {'original':case,'rows':len(row_names),'nodes':len(data),'modules':modules}

if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("trace",type=Path);a.add_argument("case",type=int)
    a.add_argument("output",type=Path);a.add_argument("--chunk-size",type=int,default=48)
    q=a.parse_args();print(json.dumps(emit(json.loads(q.trace.read_bytes()),q.case,q.output,q.chunk_size)))
