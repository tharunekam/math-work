"""Drop the two separate F/R rows' original HH pair at the shared pole."""
import hashlib,json
from pathlib import Path
from collections import Counter

f=Path(__file__).resolve().parent
source=f/'C181-joint-distinct-2HH.json'
all_rows=json.loads(source.read_bytes())
rows=[]
for r in all_rows:
    central=set(r['shared_HH_jumps'])
    original={-r['forward_pole_side']*r['forward_radius'],r['reverse_pole_side']*r['reverse_radius']}
    if central!=original:rows.append(r)
out=f/'C181-joint-novel-six.json'
out.write_text(json.dumps(rows,separators=(',',':'))+'\n')
print(json.dumps({'comprehensive_rows':len(all_rows),'exact_existing_independent_pair_unions_removed':len(all_rows)-len(rows),
                  'novel_rows':len(rows),'ordered_low_pairs':len({(r['forward_radius'],r['reverse_radius']) for r in rows}),
                  'odd_high_out_minus_in_counts':dict(Counter(r['odd_high_out_minus_in'] for r in rows)),
                  'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'novel_rows_sha256':hashlib.sha256(out.read_bytes()).hexdigest()},indent=2))
