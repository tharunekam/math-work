"""Check the four archived labelings, selected union-find decompositions and two native faces."""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import gzip
import json
import subprocess
import tempfile

here = Path(__file__).resolve().parent
base = here.parent
td = base/"tail-diagnostic"
out = td/"results"
fields = "multiplicity V E F beta tau J covered shared horizontal layer next_layer far b0 b2 bound".split()


def digest(data):
    return sha256(data).hexdigest()


def odd_check():
    I = (1,0,0,1)
    S,T,Ti = (0,-1,1,0),(1,1,0,1),(1,-1,0,1)
    def product(x,y):
        a,b,c,d=x
        w,u,v,z=y
        return a*w+b*v,a*u+b*z,c*w+d*v,c*u+d*z
    def sign(x,n):
        y=tuple(-v for v in x)
        if n:
            return min(tuple(v%n for v in x),tuple(v%n for v in y))
        return x if next(v for v in x if v)>0 else y
    R=product(S,T)
    def native(g,n):
        return {sign(product(product(g,a),b),n) for a in (I,R,product(R,R)) for b in (I,S)}
    def boundaries(face,n):
        counts=Counter()
        for g in face:
            neighbors={sign(product(g,x),n) for x in (S,T,Ti)}
            counts.update(neighbors-face)
        return counts
    values={}
    for n in (0,3,5,7,9,11):
        a,b=native(product(T,S),n),native(Ti,n)
        p=a|b
        boundary=boundaries(p,n)
        mult=dict(Counter(boundary.values()))
        assert mult==({2:3} if n==3 else {1:8,2:1} if n==5 else {1:10,2:1})
        assert len(p)==(6 if n==3 else 12)
        if not n:
            assert sorted(a)==[(1,-2,1,-1),(1,-1,1,0),(1,1,0,1),(1,2,0,1),(2,-1,1,0),(2,1,1,1)]
            assert sorted(boundaries(a,0))==[(1,-3,1,-2),(1,0,0,1),(1,0,1,1),(1,3,0,1),(2,-3,1,-1),(2,3,1,2)]
            def reflect(g):
                a,b,c,d=g
                return sign((a,-b,-c,d),0)
            assert {reflect(g) for g in a}==b
            assert {reflect(g) for g in boundaries(a,0)}==set(boundaries(b,0))
            checked=p|set(boundary)
            assert max(abs(x) for g in checked for x in g)==3
        values["integral" if not n else str(n)]={"size":len(p),"outside_multiplicities":mult}
    return values


def aggregates(r):
    rows=[dict(zip(fields,c,strict=True)) for c in r["component_classes"]]
    assert len({tuple(c.values())[1:] for c in rows})==len(rows)
    def total(key):
        return sum(c["multiplicity"]*c[key] for c in rows)
    for c in rows:
        assert c["multiplicity"]>0
        assert c["beta"]==c["E"]-c["V"]+1 and c["tau"]==c["beta"]-c["F"]>=0
        assert c["covered"]==3*c["F"]-c["shared"]
        assert 0<=c["J"]<=min(c["horizontal"],c["covered"])
        assert c["V"]==c["layer"]+c["next_layer"]+c["far"]
        B=2*c["tau"]+c["shared"]-c["F"]-2+c["b0"]+c["J"]
        assert B==c["bound"]
        if r["d"]>0:
            change=c["next_layer"]-c["layer"]
            assert change==2*c["beta"]-2+c["b0"]-c["b2"]-c["far"] and change<=B
            if r["n"]%2==0:
                assert c["horizontal"]==0
                if c["tau"]<=1: assert change<=0
                if c["tau"]==0: assert change<0
    keys={"V":"tail_vertices","E":"tail_edges","F":"faces","beta":"beta_sum","tau":"tau_sum",
          "J":"J","covered":"covered_pairs","horizontal":"horizontal_s_pairs_at_d_plus_1",
          "layer":"h","next_layer":"next_h","bound":"Euler_bound_sum"}
    assert all(total(a)==r[b] for a,b in keys.items())
    assert r["components"]==sum(c["multiplicity"] for c in rows)
    assert r["tau_max"]==max(c["tau"] for c in rows) and r["J_max"]==max(c["J"] for c in rows)
    assert r["positive_bounds"]==sum(c["multiplicity"] for c in rows if c["bound"]>0)
    assert r["positive_local_deltas"]==sum(c["multiplicity"] for c in rows if c["next_layer"]>c["layer"])
    return max(rows,key=lambda c:c["V"])


def main():
    original=json.loads((out/"receipt.json").read_text())
    summary=json.loads((out/"summary.json").read_text())
    assert original["complete"] and original["component_class_keys"]==fields
    assert digest((out/"summary.json").read_bytes())==original["summary_sha256"]
    src=base/"quotient"/"quotient_layers.cpp"
    archive=base/"quotient"/"crosscheck.jsonl"
    assert digest(src.read_bytes())==original["reviewed_quotient_source_sha256"]
    assert digest(archive.read_bytes())==original["reference_crosscheck_sha256"]
    assert src.read_bytes().split(b"// Three fixed-size bitmaps")[0]==(td/"quotient_index.hpp").read_bytes()
    assert all(digest((td/f).read_bytes())==h for f,h in original["code_sha256"].items())
    ref={r["n"]:r for r in map(json.loads,archive.read_text().splitlines())}
    independent={5:list(range(10)),40:[0,17,23,24],193:[28,30,33,37],194:[28,29,32]}
    report={"independent_inputs":{p:digest((base/p).read_bytes()) for p in [
        "deep-theory/odd-pair.md","tail-diagnostic/README.md","tail-diagnostic/results/receipt.json",
        "tail-diagnostic/results/summary.json","independent-review/tail-label-check.cpp","independent-review/review-tails.py"]},
        "pair_check":odd_check(),"cases":[]}
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/"label-check"
        flags=["g++","-std=c++17","-O3","-Wall","-Wextra","-Werror"]
        subprocess.run(flags+[str(here/"tail-label-check.cpp"),"-o",str(binary)],check=True)
        original_bin=Path(tmp)/"tails"
        subprocess.run(flags+["tails.cpp","-o",str(original_bin)],cwd=td,check=True)
        assert digest(original_bin.read_bytes())==original["executable_sha256"]
        report["original_rebuilt_binary_sha256"]=original["executable_sha256"]
        for case,summ in zip(original["cases"],summary,strict=True):
            n=case["n"]
            assert summ["n"]==n
            rowsfile=out/f"radii-{n}.jsonl"
            packed=(out/f"distances-{n}.bin.gz").read_bytes()
            data=gzip.decompress(packed)
            assert case["returncode"]==0 and case["raw_distance_bytes"]==len(data)
            assert digest(packed)==case["compressed_distance_sha256"]
            assert digest(data)==case["raw_distance_sha256"]
            assert digest(rowsfile.read_bytes())==case["per_radius_sha256"]
            rows=[json.loads(s) for s in rowsfile.read_text().splitlines()]
            h,g=ref[n]["quotient_layers"],ref[n]["layers"]
            assert Counter(data)==dict(enumerate(h))
            assert [r["d"] for r in rows]==list(range(len(h)))
            assert [r["h"] for r in rows]==h and [r["next_h"] for r in rows]==h[1:]+[0]
            for r in rows:
                assert r["n"]==n and r["tail_vertices"]==sum(h[r["d"]:])
            largest=[aggregates(r) for r in rows]
            assert all(a["tau_max"]>=b["tau_max"] for a,b in zip(rows,rows[1:]))
            assert (summ["quotient_size"],summ["quotient_diameter"],summ["full_diameter"])==(len(data),len(h)-1,len(g)-1)
            for k,layer in (("quotient",h),("full",g)):
                assert summ[k+"_peak_height"]==max(layer)
                assert summ[k+"_peak_indices"]==[j for j,x in enumerate(layer) if x==max(layer)]
            for k,prop in (("first_max_tau_le1",lambda r:r["tau_max"]<=1),
                           ("first_max_tau_zero",lambda r:r["tau_max"]==0),
                           ("first_nonpositive_aggregate_bound_suffix",lambda r:r["Euler_bound_sum"]<=0),
                           ("first_all_nonpositive_component_bounds_suffix",lambda r:r["positive_bounds"]==0)):
                assert summ[k]==1+max((r["d"] for r in rows[1:] if not prop(r)),default=0)
            for selected in summ["selected_rows"]:
                assert all(rows[selected["d"]][k]==v for k,v in selected.items())
            sign=[r["d"] for r in rows[1:] if r["Euler_bound_sum"]>0>=r["Euler_bound_sum"]-r["J"]]
            assert summ["J_changes_aggregate_bound_from_nonpositive_to_positive_at"]==sign
            run=subprocess.run([str(binary),str(n),*map(str,independent[n])],input=data,capture_output=True,check=True)
            vectors,*checks=map(json.loads,run.stdout.splitlines())
            assert vectors["h"]==h and vectors["tr"]==ref[n]["translation_counts"] and vectors["st"]==ref[n]["rotated_translation_counts"]
            rebuilt=[2*x-y+z for x,y,z in zip(h+[0],vectors["tr"]+[0],[0]+vectors["st"])]
            if not rebuilt[-1]: rebuilt.pop()
            assert rebuilt==g
            assert [r["d"] for r in checks]==independent[n]
            assert all(sorted(r["classes"])==sorted(rows[r["d"]]["component_classes"]) for r in checks)
            d=summ["quotient_peak_indices"][-1]
            c=largest[d]
            delta=c["next_layer"]-c["layer"]
            total=h[d+1]-h[d]
            report["cases"].append({"n":n,"saved_rows_audited":len(rows),"distance_bytes_certified":len(data),
                "union_find_radii":independent[n],"last_peak_radius":d,"first_rank_one":summ["first_max_tau_le1"],
                "first_rank_zero":summ["first_max_tau_zero"],"largest_peak_component_delta":delta,
                "other_peak_component_delta":total-delta,"total_peak_delta":total})
    assert [r["n"] for r in report["cases"]]==[5,40,193,194]
    report["total_rows"]=sum(x["saved_rows_audited"] for x in report["cases"])
    report["total_nonempty_positive_radii"]=report["total_rows"]-len(report["cases"])
    report["time_completed_utc"]=datetime.now(timezone.utc).isoformat()
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
