"""Regenerate the real seven-site specialization of the nine-site SAT counterexample."""
import gzip
import json
from pathlib import Path
import sys
from tight_prefix_cnf import formula, atom, OPEN, EDGES
def main(bank_file,out):
    bank=json.loads(gzip.decompress(bytes.fromhex(bank_file.read_text())))
    assert bank["q"]==1 and len(bank["entries"])==262
    rows=formula(bank)
    for i,c in enumerate((1,0,2,0,2,3)):
        rows.append([atom(OPEN.index(EDGES.index((i,6))),c)])
    largest=max(abs(x) for clause in rows for x in clause)
    out.write_text(f"p cnf {largest} {len(rows)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in rows))
if __name__=="__main__":main(Path(sys.argv[1]),Path(sys.argv[2]))
