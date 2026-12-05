"""Apply translated plane-class consistency to the previous surviving Bose embeddings."""
from pathlib import Path
from collections import Counter
import argparse,ctypes as C,json
cli=argparse.ArgumentParser();cli.add_argument("--saturate",action="store_true");cli.add_argument("--fours",action="store_true");cli.add_argument("--force-shorts",action="store_true");cli.add_argument("--host-existence",action="store_true");args=cli.parse_args()
r=Path(__file__).parent;cases=json.loads((r/'rigid-bose-screen.json').read_text())['survivors'];first=json.loads((r/'forced-host-scan.json').read_text())['trials'];lib=C.CDLL('/tmp/check-plane-classes.so');lib.check_plane_classes.argtypes=[C.POINTER(C.c_short),C.POINTER(C.c_int),C.POINTER(C.c_longlong)]
measure=lib.intersect_plane_classes if args.fours else lib.saturate_plane_classes if args.saturate else lib.check_plane_classes;measure.argtypes=lib.check_plane_classes.argtypes
lib.force_plane_shorts.argtypes=lib.check_plane_classes.argtypes+[C.POINTER(C.c_int)]
if args.host_existence:lib.possible_vector_hosts.argtypes=lib.force_plane_shorts.argtypes
def id(v):return sum(x*3**k for k,x in enumerate(reversed(v)))
out=[];hist=Counter()
for last in first:
    if last['status']:continue
    i=last['initial_survivor_index'];case=cases[i];K=case['rows'];p=case['phases'];D=(C.c_short*2187)(*([-1]*2187));D[1]=D[2]=0
    for a,b,c in case['specification']:
        t=K[a]+[p[a]],K[b]+[p[b]],K[c]+[(p[c]+1)%3];v=id(tuple(sum(x)%3 for x in zip(*t)))
        for x in t:
            for y in t:
                if x!=y:D[id(tuple((u-w)%3 for u,w in zip(x,y)))]=v
    w=(C.c_int*7)();stats=(C.c_longlong*3)();count=C.c_int();status=lib.possible_vector_hosts(D,w,stats,C.byref(count)) if args.host_existence else lib.force_plane_shorts(D,w,stats,C.byref(count)) if args.force_shorts else measure(D,w,stats);hist[status]+=1
    out.append({'initial_survivor_index':i,'status':status,'inferred_short_count':count.value,'witness':list(w),'nodes_unions_roots':list(stats)})
    if len(out)%20==0:print(len(out),dict(hist),flush=True)
(r/('host-existence-scan.json' if args.host_existence else 'forced-short-scan.json' if args.force_shorts else 'quad-class-scan.json' if args.fours else 'saturated-class-scan.json' if args.saturate else 'plane-class-scan.json')).write_text(json.dumps({'outcomes':dict(hist),'trials':out},indent=2)+'\n');print('complete',dict(hist),flush=True)
