import json
from pathlib import Path
report=json.loads(Path("results.json").read_text())
base=json.loads(Path("census-core.json").read_text())
D=int(base["measure_denominator_per_parity"])*(1<<60)
assert D==int(report["source_parity_denominator"])
num=[0,0]
rows=Path("graph-counts.tsv").read_text().splitlines()
assert len(rows)==966
for i,row in enumerate(rows):
 k,s,delta,*counts=map(int,row.split())
 assert divmod(i,483)==(k,s) and len(counts)==5 and counts==sorted(counts)
 assert 0<=delta<1<<60 and counts[0]>=int(base["by_binary_signature"][k][s])
 num[k]+=counts[-1]*((1<<60)-delta)
assert list(map(str,num))==report["numerators_by_parity"]
assert str(sum(num))==report["total_numerator"] and str(2*D)==report["total_denominator"]
print("966/966 refined rows; exact aggregate numerators and denominator agree")
