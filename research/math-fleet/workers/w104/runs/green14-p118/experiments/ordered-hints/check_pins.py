"""Compare the literal pins in every proof against the independently recovered W04 path."""
import ast, json, re, sys
from pathlib import Path
paths=json.loads(Path(sys.argv[1]).read_bytes())
folder=Path(sys.argv[2])
for key in sys.argv[3:]:
    line=next(x for x in (folder/('RawRUP'+key+'.lean')).read_text().splitlines() if x.startswith('def pins :'))
    rhs=line.split(':=',1)[1].strip().replace('true','True').replace('false','False')
    actual=[list(x) for x in ast.literal_eval(rhs)]
    expected=[[118,True],[217,True]]+[[k,False] for k in range(108,118)]+paths[key]
    if actual!=expected:raise ValueError('source pins differ for '+key)
    print(key,len(expected))
