"""Check the largest corner label needed by each fixed 176-square complement."""
import hashlib
import json
from pathlib import Path
from corner_patch import corner_masks,min_bound
from validate_corner_patch import disjoint_by_label,grid_families


def audit(square,side=30):
    allowed=[k for k in range(1,52) if not (int(square,16)>>(k-1))&1]
    small=[k for k in allowed if k<side]
    limit=len(small)-5
    choices={}
    visits=states=0
    for k in small:
        masks,n=corner_masks(side,k,limit,allowed)
        check,q,_=grid_families(side,k,limit,allowed)
        assert check==masks
        choices[k]=masks
        visits+=n
        states+=q
    first=min_bound(choices,4)
    cutoff=side if first is None else first[0]
    assert not disjoint_by_label(choices,cutoff-1,4,side)
    if cutoff<side:
        assert disjoint_by_label(choices,cutoff,4,side)
    payload=json.dumps(choices,sort_keys=True,separators=(",",":")).encode()
    return dict(square_126=square,side=side,small=small,min_corner_maximum=cutoff,
                main_nodes=visits,independent_states=states,masks_sha256=hashlib.sha256(payload).hexdigest())


if __name__=="__main__":
    source=Path(__file__).resolve().parent/"fixed-region-complete.json"
    original=json.loads(source.read_bytes())["witnesses"]
    print(json.dumps([audit(row["square_mask"]) for row in original],indent=2))
