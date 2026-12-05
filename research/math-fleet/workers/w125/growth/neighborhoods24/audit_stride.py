"""Reproduce independent decimal comparisons for the strided high-index enumerator."""
import random
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
MARK = "            if(!residues["
CHECK = """            Wide original=Wide(n)*(n+1)/2, slow=0, pos=1;
            while(original>=10) {
                unsigned a=original%10,b=original/10%10;
                slow+=Wide(diff(a,b))*pos;
                pos*=10;
                original/=10;
            }
            if(slow!=Wide(upper_diff)*split+lower_diff) throw "difference mismatch";
"""


def audit():
    text = (HERE / "stride.cc").read_text()
    if text.count(MARK) != 1:
        raise ValueError("Expected exactly one modular check in the pinned source")
    source_wide = HERE.parent / "repdigit-neighborhoods" / "wide-search.cpp"
    rng = random.Random(20261205)
    starts = [200000000, 153373459223, 333098297181, 333395920254,
              1054092553388, 1154700538378, 1247219128924, 1414213562372]
    starts.extend(rng.randrange(200000000, 1499999000000) for _ in range(12))
    if any(a + 500000 >= b for a, b in zip(sorted(starts), sorted(starts)[1:])):
        raise ValueError("Test intervals overlap")
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        checked = work / "checked.cc"
        checked.write_text(text.replace(MARK, CHECK + MARK))
        executables = []
        for src, name in ((checked, "stride"), (source_wide, "wide")):
            exe = work / name
            subprocess.run(["g++", "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
            executables.append(exe)
        for lo in starts:
            outputs = [subprocess.check_output([str(exe), str(lo), str(lo + 500000)])
                       for exe in executables]
            if outputs[0] != outputs[1]:
                raise ValueError(f"Independent high-index scan disagrees at {lo}")
    print("All digit-at-a-time comparisons and both search outputs agree in 20 disjoint intervals.")
    print("Checked 10000020 input indices.")


if __name__ == "__main__":
    audit()
