"""Losslessly archive and check signed-root transcripts against the initial 180-label census."""
from collections import Counter
from pathlib import Path
import sys,json,hashlib,zlib,base64
d=Path('.');frontier=json.loads(Path(sys.argv[1]).read_bytes())
hist=set(frontier['completely_excluded_sums'])|{r['sum']for r in frontier['uncompleted']}
assert len(hist)==180
def sha(b):return hashlib.sha256(b).hexdigest()
def proc(name):
    data=Path(name+'.tsv').read_bytes()
    rows=[r.split()for r in data.decode('ascii').splitlines()]
    assert [int(r[0])for r in rows]==list(range(2187)) and all(r[1]in ['EXCLUDED','STATIC']for r in rows)
    expanded={int(r[0])for r in rows if r[1]=='EXCLUDED'}
    counts=Counter(r[1]for r in rows);nodes=sum(int(r[2])for r in rows)
    return {'status_counts':dict(counts),'visited_nodes':nodes,'static_among_initial_180':len(hist-expanded),
    'outside_initial_180_that_entered_tree':len(expanded-hist),'maximum_nodes_for_any_sum':max(int(r[2])for r in rows),
    'tsv_encoding':'ASCII, zlib then base64','tsv_sha256':sha(data),'tsv_zlib_base64':base64.b64encode(zlib.compress(data,9)).decode('ascii')}
names=sys.argv[2:]
out={'sample':323,'conditional_plane':1,'conditional_membership':238,'required_points':18,'optional_points':597,
 'expanded_cases_by_mode':{n:proc(n)for n in names},'original_census_180_digest':sha(Path(sys.argv[1]).read_bytes()),
 'input_sha256':{p:sha(Path(p).read_bytes())for p in ['data.txt','forbid.bin','independent.cpp','prepare.py','positive-control.cpp']},
 'positive_controls':{'retained_all_signed_facts':{'size':27,'true_branch_assignments':0},'retained_partial_signed_facts':{'size':27,'true_branch_assignments':9},'erased_all_signed_facts':{'size':27,'true_branch_assignments':36}},
 'scope':'no 27-point translated Steiner plane occupies the prescribed envelope and contains the 18 required points','ambient_theorem_solved':False}
print(json.dumps(out,separators=(',',':'),sort_keys=True))
