"""Finite prefix information on the separate cubefull remark in A379773."""
import json
from records import records

_, rows=records(10**34)
hits=[(i,n,e,s) for i,(n,e,s) in enumerate(rows,1) if min(e)>=3]
above_68=[row for row in hits if row[0]>=69]
assert len(rows)==502 and len(hits)==293
assert hits[0][:2]==(14,108000)
assert above_68[0][:2]==(71,591666768000)
assert hits[-1][:2]==(502,9307479415710386738957607878400000)
print(json.dumps(dict(bound=10**34,records=len(rows),cubefull_records=len(hits),
                      first=hits[0],first_after_68=above_68[0],last=hits[-1]),indent=2))
