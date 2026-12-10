"""After patch_degree_first.py, add an optional deterministic domain-tie score.

Use E64_RANK=8 to prefer rows of smaller remaining deficit. E64_RANK=10
also reverses the binary-tree leaf order. Without that environment variable
the original split score is unchanged. This changes candidate ordering only,
not degree or geometric pruning predicates.
"""
from pathlib import Path
import argparse
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("input", type=Path)
p.add_argument("output", type=Path)
args = p.parse_args()
text = args.input.read_text()
changes = [
    ("struct Solver {", "int alt=0;\nstruct Solver {"),
    ("    Solver s;", '    Solver s;\n    if (std::getenv("E64_RANK")) alt=std::atoi(std::getenv("E64_RANK"));'),
    ("auto rate=std::make_tuple(int(preferExtra && v<31),pop(domain),int(v<31),v);",
     """int extraPriority = (v<31);
            int rank = v;
            if((alt&1) && v>=31) rank=65-v;
            if((alt&2) && v<16) rank=15-v;
            if(alt&4) rank=rank*2+(1-s);
            if(alt&8) rank+=deficit*128;
            if(alt&16) rank+=(3-deficit)*128;
            int dx=pop(domain);
            if((alt&32) && v>=31) dx=dx*8+(3-deficit);
            if((alt&64) && v>=31) dx=dx*8+deficit;
            auto rate=std::make_tuple(int(preferExtra && extraPriority),dx,int(v<31),rank);"""),
]
for old, new in changes:
    assert text.count(old) == 1, old
    text = text.replace(old, new)
args.output.write_text(text)
