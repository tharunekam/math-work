"""Independently replay the critical-star policies and the directional bounds."""
from pathlib import Path
import json
import subprocess
import tempfile
from verify import ROOT, EDGES, CERT, check_facets, balanced_pentagon

def main():
    adj=check_facets()
    points=[]; fields=[]; bases=[]
    flats=dict(json.loads((ROOT/"star-flat-directions.json").read_text()))
    charts = {row[0]:(row[1],row[2:]) for row in json.loads((ROOT/"star-flat-colorings.json").read_text())}
    assert charts.keys() == flats.keys()
    mixtures=(ROOT/"star-mixtures.txt").read_text().splitlines()
    for chunk in CERT["chunks"]:
        for line in (ROOT/chunk["file"]).read_text().splitlines():
            vec,opts=([int(x) for x in t.split()] for t in line.split(" | "))
            i=len(points)
            points.append(vec); fields.append(vec+opts[4:])
            if i not in flats: continue
            assert balanced_pentagon(vec,adj)
            mask=sum(1<<k for k,x in enumerate(vec) if x)
            classes={}
            for k,x in enumerate(vec):
                if x:
                    n=mask&adj[k]
                    classes[n]=classes.get(n,0)|(1<<k)
            assert len(classes)==5
            bases.append([i,*classes.values(),len(flats[i]),*flats[i]])
    assert len(bases)==len(flats)==102
    for center, (support,colors) in charts.items():
        assert len(colors)==16 and all(x in (-1,0,1,2,3,4) for x in colors)
        assert support == sum(1<<i for i,x in enumerate(colors) if x>=0)
        assert center in flats[center]
        union=0
        for i in flats[center]:
            v=points[i]
            union |= sum(1<<j for j,x in enumerate(v) if x)
            assert all(5*sum(x for j,x in enumerate(v) if colors[j]==k)==sum(v) for k in range(5))
        assert union==support
        for i,j in EDGES:
            if (support>>i & 1) and (support>>j & 1):
                assert (colors[i]-colors[j]) % 5 in (1,4)
    assert all(not any((adj[i] >> a & 1) and (adj[i] >> b & 1) for a,b in EDGES) for i in range(16))
    lines=[f"{len(EDGES)} {len(points)} {len(bases)} {len(mixtures)}"]
    lines += [" ".join(map(str,x)) for x in EDGES+fields+bases]
    with tempfile.TemporaryDirectory() as tmp:
        target=Path(tmp)/"stars"
        subprocess.run(["c++","-std=c++20","-O3","-Wall","-Wextra","-pedantic",
                        str(ROOT/"stars.cpp"),"-o",str(target)],check=True)
        out=subprocess.run([target],input="\n".join(lines+mixtures)+"\n",text=True,
                           check=True,capture_output=True)
    a,b,c,f,g=map(int,out.stdout.split())
    assert (a,b,c)==(1748063,259221,892) and a+b+c==102*19688
    assert f==sum(map(len,flats.values())) and g>0
    print(json.dumps(dict(segments=a+b+c,original_minimizer=a,another_mask=b,
                          mixed=c,flat_directions=f,minimum_positive_derivative_gap="3/4000",
                          attaining_pairs=g, common_pentagon_colorings=len(charts),
                          all_direction_radius="3/1283"),indent=2))
if __name__=="__main__": main()
