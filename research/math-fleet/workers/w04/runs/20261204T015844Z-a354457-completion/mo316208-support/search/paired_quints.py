"""Enumerate all neutral five-HH-arc midpoint tiles on the paired C181 interface."""
import json
from pathlib import Path
from paired_cap import geometry
from wide_extension import midpoint_candidates,small_tiles
from direct_cap import restrict_group
from translated_sat import cycle_sets
here=Path(__file__).parent;C,p,b,O,I,_=geometry();ou=[a for a in O if a>=0 and a!=131];ins=[z for z in I if z>=0 and z!=143];raw,_=midpoint_candidates(ou,ins);groups={m:restrict_group(e for e in w if O[e[0]]!=I[e[1]])[0] for m,w in raw.items()};t,q,f=small_tiles(groups,5);print('neutral arities',len(t),len(q),len(f),flush=True)
verified=[row for row in sorted(f) if not cycle_sets(b+p+list(row))];(here/'C181-paired-quints.json').write_text(json.dumps(verified,separators=(',',':'))+'\n');print('acyclic quints',len(verified),flush=True)
