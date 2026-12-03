"""Use the proved list-fold normalization for pending circle-of-dimensions checks."""
from pathlib import Path
own=Path(__file__).resolve().parent.parent
for g in range(2,40):
 p=own/(f'ActiveGroup{g:02}.lean')
 if (p.with_suffix('.olean')).exists():continue
 s=p.read_text()
 s=s.replace('import ActivePartitions','import FastSchedule').replace('  interval_cases j','  rw [←testChunk_eq]\n  interval_cases j')
 p.write_text(s)
