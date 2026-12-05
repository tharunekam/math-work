"""Build an occurrence index by masking balanced subtrees of consecutive geometric rows."""
from pathlib import Path
import sys
d=Path(__file__).resolve().parent;out=Path(sys.argv[1]);s=(d/'Queue.lean').read_text().replace('W40OccurrenceQueue','W40TreeQueue')
a=s.index('structure Database');b=s.index('structure Work',a);s=s[:a]+(d/'Tree.lean.in').read_text()+'\n'+s[b:]
pos=s.index('def drain ');s=s[:pos]+(d/'Query.lean.in').read_text()+s[pos:];s=s.replace('scan ((db.occurrences[b]?).getD []) {s with pending := bs}','query b db.occurrences {s with pending := bs}')
(out/'TreeQueue.lean').write_text(s)
for a,b in [('QueueEntries','TreeEntries'),('QueuePilot','TreePilot')]:
 s=(d/(a+'.lean')).read_text().replace('import QueueEntries','import TreeEntries').replace('import Queue\n','import TreeQueue\n').replace('W40QueueEntries','W40TreeEntries').replace('W40OccurrenceQueue','W40TreeQueue');(out/(b+'.lean')).write_text(s)
