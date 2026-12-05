"""Export all surviving gcd edges from the existing index, retaining both rational endpoints."""
from pathlib import Path
import subprocess
import sys

p = Path(__file__).resolve().parent
from prepare import sources
src=sources()
header = (src / "indexed_origins.hpp").read_text()
start = header.index("                ++edges;")
end = header.index("        };", start)
body = r'''                ++edges; int k=ceil[0]<ceil[1]?0:1;largest=std::max(largest,ceil[k]);
                out<<"[\"edge\",["<<a<<","<<b<<","<<c<<"],"<<sign<<",\""<<v.x<<"\",\""<<w.x<<"\"]\n";
'''
assert header.count("                ++edges;") == 1
(p / "pair_edges.hpp").write_text(header[:start] + body + header[end:])
driver = (src / "general_indexed_ball.cpp").read_text()
(p / "pair_edges.cpp").write_text(driver.replace('"indexed_origins.hpp"', '"pair_edges.hpp"'))
subprocess.run(["g++","-std=c++20","-O3","-I",str(src),str(p / "pair_edges.cpp"),"-lgmpxx","-lgmp","-o",str(p/"pair_edges")],check=True)
r=sys.argv[1]; name=sys.argv[2]
with (p / name).open() as i, (p / (name+".points")).open("w") as o:
    subprocess.run([str(p/"pair_edges"),r,str(p/(name+".edges")),"all"],stdin=i,stdout=o,check=True)
