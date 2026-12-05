from bounds import intervals
from smallest import small_inputs
import sys
cap=int(sys.argv[1])
triples=small_inputs(cap) if sys.argv[2:] == ['smallest'] else None
for interval in intervals(cap,triples):
    print(*interval)
