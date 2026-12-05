"""Replace whole-array copy/update by six base-four immutable path updates."""
from pathlib import Path
import sys
d=Path(__file__).resolve().parent;out=Path(sys.argv[1]);s=(d/'Queue.lean').read_text()
s=s.replace('W40OccurrenceQueue','W40TrieQueue').replace('structure Database where',(d/'Trie.lean.in').read_text()+'structure Database where')
s=s.replace('Array (List Encoded)','Buckets').replace('pages.modify p (fun rs => r::rs)','push 6 p r pages').replace('Array.replicate 2080 []','Buckets.empty').replace('((db.occurrences[b]?).getD [])','(bucket b db.occurrences)')
(out/'TrieQueue.lean').write_text(s);s=(d/'QueueEntries.lean').read_text().replace('import Queue','import TrieQueue').replace('W40OccurrenceQueue','W40TrieQueue').replace('W40QueueEntries','W40TrieEntries');(out/'TrieEntries.lean').write_text(s)
s=(d/'QueuePilot.lean').read_text().replace('import QueueEntries','import TrieEntries').replace('W40QueueEntries','W40TrieEntries');(out/'TriePilot.lean').write_text(s)
