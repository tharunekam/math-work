"""Verify that each low-order candidate is either explicitly kept or excluded."""
from argparse import ArgumentParser
from hashlib import file_digest, sha1
import json
from pathlib import Path
import sys

PINS = {"fewdist.py":"0beea0805d687670e8ecae5c9e04b10ac6771131","certificates/generate.py":"c31a10f078aafaa7cf46b6d28901af9d50b516fc","certificates/L5.json":"8ea77db1b88beeb8e667affba9e8405cbf9a7390","certificates/L6.json":"f1f9493e2d76640b782bba91c7ecc6019d818ae4","certificates/L7.json":"ab9db2a15ace697740f3dee3af1516301d498f41"}
EXPECTED = {5:(1193,922,271),6:(537230,20229,517001),7:(14732,4667,10065)}
ASSETS = {
    5:("level5.jsonl","d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a"),
    6:("level6.jsonl.gz","64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab"),
    7:("level7.jsonl.gz","c47aea92412ce3a73d6267934421489d3a283b7b00cde6b592d15fcc743652f3")
}

def run(n, root, assets, jobs, work):
    for name,pin in PINS.items():
        data=(root/name).read_bytes()
        assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==pin,name
    filename, digest=ASSETS[n]
    with (assets/filename).open("rb") as f:
        assert file_digest(f,"sha256").hexdigest()==digest
    sys.path.insert(0,str((root/"certificates").resolve()))
    import generate as g

    work.mkdir(exist_ok=True,parents=True)
    possible=g.candidates(n,jobs,str(work))
    kept={g.canonical(w) for w in g.kept(n)}
    forbidden=g.certified(assets/filename)[n]
    assert possible==kept|forbidden
    assert kept.isdisjoint(forbidden)
    counts=len(possible),len(kept),len(forbidden)
    assert counts==EXPECTED[n],counts
    return {"source":"f60293a1805d5574a842e128c09d9d1d884dc78c","order":n,
            "candidates":counts[0],"kept":counts[1],"excludedByPublishedCertificates":counts[2],
            "missingOrExtraCandidates":0,"overlapBetweenKeptAndExcluded":0}

if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("n",type=int,choices=EXPECTED)
    parser.add_argument("source",type=Path)
    parser.add_argument("assets",type=Path)
    parser.add_argument("work",type=Path)
    parser.add_argument("--jobs",type=int,default=1)
    args=parser.parse_args()
    print(json.dumps(run(args.n,args.source,args.assets,args.jobs,args.work),indent=2))
