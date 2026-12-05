from pathlib import Path
from itertools import combinations
from collections import defaultdict
import json,sys
from degree_lp import generate
from emit_degree import emit

def mask(row):
    return int(row[::-1],2)
def proof_case(n,goal,parent,base,bundle):
    positive=sorted(mask(link) for sid,link,tid,perm in (row.split() for row in bundle) if int(sid)==parent)
    assert len(set(positive))==len(positive)
    m=mask(base)
    cert=generate(n,m,goal,positive)
    name=f'CensusN{n+1}E{goal}P{parent}'
    return name, cert, emit(cert,name)
