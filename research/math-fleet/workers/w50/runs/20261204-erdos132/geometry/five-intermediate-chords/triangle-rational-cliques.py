"""Check rational fixed seed/phases from the triangle number-field intersections."""
import argparse
from fractions import Fraction
from pathlib import Path
import json
import runpy

fixed=runpy.run_path(str(Path(__file__).with_name("triangle-endpoint-cliques.py")))["fixed_grade"]


def evaluate(coeff,x):
    total=Fraction(0)
    for t in reversed(coeff):
        total=total*x+int(t)
    return total


def rational_atom(row, field, atom, chart):
    f=field["f"]
    if len(f)!=2 or len(atom["p"])!=2:
        return None
    t=Fraction(-int(f[0]),int(f[1]))
    a,b=(evaluate(q,t) for q in atom["p"])
    assert b
    return fixed(chart,t/int(row["scale"]),v=-a/b,count_rare=True)


def grade(data):
    completed=[]
    pending=[]
    for row in data["results"]:
        for field in row["eligible"]:
            if len(field["wild"])>=10:
                pending.append({"unrestricted_phase":field["f"]})
            for atom in field["atoms"]:
                result=rational_atom(row,field,atom,data["chart"])
                if result is None:
                    pending.append({"phase":row["phasePolynomial"],"atom":atom})
                else:
                    completed.append(result)
    return {"chart":data["chart"],"graded":completed,"pending":pending}


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("fields")
    args=p.parse_args()
    d=grade(json.loads(Path(args.fields).read_text()))
    print(json.dumps(d,separators=(",",":")))
