# Independently verify ordered mask coverage of the rank wrapper.
# Run from the directory containing radius11-ac.cpp and radius12-rank.cpp.
from pathlib import Path
import subprocess, itertools, random

s = Path("radius11-ac.cpp").read_text()
assert s.count("void check(U R){all++;") == 1
Path("rank-control-core.cpp").write_text(s.replace(
    "void check(U R){all++;", 'void check(U R){all++;cout<<"mask="<<R<<"\\n";return;'))
Path("rank-control.cpp").write_text(Path("radius12-rank.cpp").read_text().replace(
    "radius11-ac.cpp", "rank-control-core.cpp"))
subprocess.run(["g++", "-O3", "-std=c++17", "rank-control.cpp", "-o", "rank-control"], check=True)
pre = (3, 4, 6)
comb = list(itertools.combinations(range(7, 28), 9))
assert len(comb) == 293930
rng = random.Random(854)
tests = [(201552,211552),(211552,221552),(221552,231552),(231552,241552),(241552,245310)]
for _ in range(20):
    a = rng.randrange(len(comb))
    tests.append((a, min(len(comb), a+rng.randrange(1,200))))
count = 0
for a,b in tests:
    p = subprocess.run(["./rank-control","12","3","4","6",str(a),str(b)],
                       capture_output=True,text=True,check=True)
    got = [int(x[5:]) for x in p.stdout.splitlines() if x.startswith("mask=")]
    expect = [sum(1<<i for i in pre+c) for c in comb[a:b]]
    assert got == expect
    count += len(got)
assert all(c[0]==9 for c in comb[201552:245310])
assert comb[201551][0]==8 and comb[245310][0]==10
print(f"Independent itertools ordered mask replay: {len(tests)} ranges, {count} masks, mismatches=0; all processes exit 0.")
