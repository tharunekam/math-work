"""Reproduce the 174 concrete starting graphs in the order of twins.cpp.

Only the finite list is imported into Lean. The C++ search and witness
classifier are replaced by an emitter. A downstream proof must show
membership and transfer edges for an arbitrary valid incidence structure.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import subprocess
import sys


def generate(source):
    a=source.index("void solve(Case &c)")
    b=source.index("vector<Perm> perms;")
    source=source[:a]+"""void solve(Case &c){
 for(int s:{0,1})for(int x=0;x<35;++x)printf("%llx ",c.a[s][x]);
 puts("");
}
"""+source[b:]
    with TemporaryDirectory() as d:
        cpp=Path(d)/"starts.cpp"
        exe=Path(d)/"starts"
        cpp.write_text(source)
        subprocess.run(["g++","-std=c++17","-O2",str(cpp),"-o",str(exe)],check=True)
        data=subprocess.run([str(exe)],text=True,capture_output=True,check=True).stdout
    starts=[]
    for line in data.splitlines():
        if len(line.split())!=70:
            continue
        rows=[int(z,16) for z in line.split()]
        assert all(0<=v<2**35 and v.bit_count()<=3 for v in rows)
        assert all((rows[x]>>y)%2==(rows[35+y]>>x)%2
                   for x in range(35) for y in range(35))
        starts.append(tuple(sum(rows[35*s+x]<<(35*x) for x in range(35)) for s in range(2)))
    assert len(starts)==len(set(starts))==174
    return starts


def lean(starts):
    return """import Mathlib

/-! The 174 ordered twin-tree starts for the nonbinary case.
Session sess-20261210-0059-a615. -/
namespace Cage70.TwinSearch

def starts : List (ℕ × ℕ) :=
  ["""+",\n   ".join(f"({hex(p)},{hex(l)})" for p,l in starts)+"""]

end Cage70.TwinSearch
"""


if __name__=="__main__":
    path=Path(sys.argv[1])
    starts=generate(path.read_text())
    output=lean(starts).encode()
    Path(sys.argv[2]).write_bytes(output)
    print("twins.cpp",hashlib.sha256(path.read_bytes()).hexdigest())
    print("TwinStarts.lean",len(output),hashlib.sha256(output).hexdigest())
