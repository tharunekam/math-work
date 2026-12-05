"""Audit the hosted census archive against its immutable source packets."""
import base64
import gzip
import hashlib
import io
import json
import os
from collections import Counter
from math import prod
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, HTTPRedirectHandler, build_opener, urlopen
from zipfile import ZipFile

ARTIFACT=15955687057
DIGEST="6814e19e1afab9b64c15246b571b820b91141663789145bd9b92ae8259066289"
REVISION="ee8210b117167a667cddcc05552c0fa2766f0652"
ROOT=Path("source/research/math-fleet/workers/w122/mo-511399")
FIBERS=ROOT/"sadowski-special-fibers"

class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        return None

request=Request(
    "https://api.github.com/repos/tharunekam/math-work/actions/artifacts/%d/zip" % ARTIFACT,
    headers={"Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],
             "Accept":"application/vnd.github+json"})
try:
    response=build_opener(NoRedirect).open(request,timeout=60)
    archive=response.read()
except HTTPError as error:
    assert error.code in (301,302,303,307,308)
    with urlopen(error.headers["Location"],timeout=60) as response:
        archive=response.read()
assert hashlib.sha256(archive).hexdigest()==DIGEST
with ZipFile(io.BytesIO(archive)) as zipped:
    assert set(zipped.namelist())=={"complete-prefix-16032.json","wide-audit-16032.json"}
    complete=json.loads(zipped.read("complete-prefix-16032.json"))
    audit=json.loads(zipped.read("wide-audit-16032.json"))
assert complete["revision"]==audit["revision"]==REVISION
assert audit["index_range"]==[0,16032] and complete["models"]==16032

models=[json.loads(line) for line in gzip.open(ROOT/"prescribed-inputs/wide-complete.jsonl.gz","rt")]
models.sort(key=lambda row:(-len(row["marks"]),row["abc"]))
assert len(models)==len({tuple(row["abc"]) for row in models})==16032
records={}
for name,digest in audit["packet_hashes"].items():
    compressed=base64.b64decode((FIBERS/"wide-global"/name).read_bytes().strip(),validate=True)
    assert hashlib.sha256(compressed).hexdigest()==digest
    rows=json.loads(gzip.decompress(compressed))
    shard=int(name.split("-")[1])
    begin=int(name.split("-")[3].split(".")[0])
    assert [row[0] for row in rows]==list(range(shard+8*begin,min(16032,shard+8*(begin+50)),8))
    for index,rank,proof in rows:
        assert index not in records
        assert rank["abc"]==models[index]["abc"]
        records[index]=(rank,proof)
assert len(audit["packet_hashes"])==328 and set(records)==set(range(16032))

exceptions={row["index"]:row for row in json.loads((FIBERS/"forty-one-exceptions.json").read_bytes())["models"]}
supplemental={row[0]:row for row in audit["supplemental_torsion"]}
counts=Counter()
holes=[]
ranked=[]
effective=[]
norms=0
maximum_rank=0
for index,(rank,proof) in sorted(records.items()):
    abc=rank["abc"]
    assert 0<abc[0]<abc[1]<abc[2]
    if not proof or "marks" not in proof:
        row=exceptions[index]
        assert row["abc"]==abc and (row["paired"] or row["quartic"])
        marks=row["marks"]
        assert len(marks)==2
        holes.append(index)
    else:
        assert proof["abc"]==abc
        marks=proof["marks"]
        if proof.get("method")=="effective-pell-orbits":
            effective.append(index)
        else:
            dimension=proof["rank"]
            assert dimension==rank["lower"]==rank["upper"]==len(rank["reduced"])
            if dimension!=proof["kummer"]:
                assert supplemental[index][1]==abc
                assert supplemental[index][2]["free_rank"]==dimension
            assert proof["cuts"][1]<proof["cuts"][0]
            assert proof["scale"][1]<proof["scale"][0]
            ranked.append(index)
            norms+=proof["norms"]
            maximum_rank=max(maximum_rank,dimension)
    assert marks==sorted(marks)
    assert len(marks)==len({x for x,y in marks})
    assert all(x>0 and y>0 and y*y==prod(1+a*x for a in abc) for x,y in marks)
    assert set(map(tuple,models[index]["marks"]))<=set(map(tuple,marks))
    counts[len(marks)]+=1

assert counts==Counter({2:15902,3:130})
assert len(ranked)==15992 and not effective and len(holes)==40
assert holes==complete["exceptions"]==[row[0] for row in audit["unfinished"]]
assert set(exceptions)-set(holes)=={10589}
assert records[10589][1]["marks"] and records[11522][1]["rank"]==4
assert records[11522][1]["marks"]==[[1,273420],[8,6180265]]
assert norms==audit["norm_candidates"]==complete["initial_norm_candidates"]==9812627
assert maximum_rank==audit["highest_rank"]==complete["maximum_lattice_rank"]==9
assert complete["unresolved"]==0
assert complete["counts"]=={str(key):value for key,value in counts.items()}
assert len(supplemental)==complete["torsion_independence_checks"]==15
summary={
    "source":REVISION,"artifact":ARTIFACT,"sha256":DIGEST,"canonical_indices":len(records),
    "distinct_coefficient_triples":len({tuple(row["abc"]) for row in models}),
    "packets":len(audit["packet_hashes"]),"counts":counts,"rank_lattice":len(ranked),
    "effective_norm_rows":effective,"exception_indices":holes,
    "recovered_exception":10589,"former_blocker":{"index":11522,"rank":4,"marks":records[11522][1]["marks"]},
    "initial_norm_candidates":norms,"maximum_lattice_rank":maximum_rank,
    "canonical_keys_sha256":hashlib.sha256(json.dumps([[i,models[i]["abc"]] for i in range(16032)],separators=(",",":")).encode()).hexdigest()
}
print("W122_CENSUS_AUDIT "+json.dumps(summary,separators=(",",":")),flush=True)
print("W122_CENSUS_ARCHIVE "+base64.b64encode(archive).decode(),flush=True)
