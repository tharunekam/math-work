"""Recover all 4,835 indexed obstruction proofs and their 13 foundation sources from Git."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ACCEPTED = "6e8fa2541f4853486857130c5bc82f5bd4694909"
ROOT = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
FILES = ["certificates/emit_indexed_six.py","certificates/four_colour_kernel.py",
         "certificates/models.tsv","certificates/four-6.jsonl.gz","checks/emit_pattern_certificate.py",
         "certificates/indexed-six-source-hashes.json","certificates/receipts/six-index-dependencies.log"]
FOUNDATION = ("finite/PlanarGram finite/MixedGram finite/PatternSoundness finite/PatternRestriction "
              "certificates/CoverageCore certificates/CoverageRows certificates/CoverageCatalogue "
              "certificates/CoverageRooted certificates/EarlyCoverage certificates/ReducedExcluded "
              "certificates/AlgebraicCatalogue certificates/SixForbidden certificates/SixBounds").split()

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(repo, rel):
    return subprocess.check_output(["git","-C",str(repo),"show",ACCEPTED+":"+(ROOT/rel).as_posix()])

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    repo=args.repo.resolve()
    out=args.output.resolve()
    out.mkdir(parents=True)
    evidence={}
    with TemporaryDirectory(dir=out) as scratch:
        scratch=Path(scratch)
        for rel in FILES:
            raw=blob(repo,rel)
            dest=scratch/rel
            dest.parent.mkdir(exist_ok=True,parents=True)
            dest.write_bytes(raw)
            evidence[rel]=sha(raw)
        cert=scratch/"certificates"
        sys.path[:0]=[str(cert),str(scratch/"checks")]
        from emit_indexed_six import generate, SHARDS
        baseline=json.loads((cert/"indexed-six-source-hashes.json").read_bytes())["source_sha256"]
        if len(baseline)!=617:
            raise ValueError("unexpected prior source count")
        proof=out/"source"
        proof.mkdir()
        for shard in [*range(SHARDS),"all"]:
            generate(cert,proof,shard)
        files={f.name:sha(f.read_bytes()) for f in sorted(proof.glob("*.lean"))}
        if files!=baseline:
            raise ValueError("generated sources differ from the accepted source map")
        sizes={f.name:f.stat().st_size for f in proof.glob("*.lean")}
        log=(cert/"receipts/six-index-dependencies.log").read_text(encoding="utf-8-sig")
        amounts={name:digest for digest,name in re.findall(r"([0-9a-f]{64})\s+(\w+\.lean)\s*$",log,re.M)}
        foundation=out/"foundation"
        foundation.mkdir()
        for rel in FOUNDATION:
            dest=foundation/(Path(rel).name+".lean")
            raw=blob(repo,rel+".lean")
            if sha(raw)!=amounts.get(dest.name):
                raise ValueError("foundation source differs from kernel receipt: "+dest.name)
            dest.write_bytes(raw)
        if len(amounts)!=13:
            raise ValueError("expected thirteen sources in the raw foundation kernel receipt")
        wrappers=0
        for f in proof.glob("SixFPage*.lean"):
            wrappers+=len(re.findall(r"^theorem actual\d+ : impossibleAt \d+ := by",f.read_text(),re.M))
        if wrappers!=4835:
            raise ValueError("incorrect number of exact catalogue-index wrappers")
        report={"source_git":ACCEPTED,"original_dependences_git":"9a45df90509f30f0c48910ed4435dc08bbe0da73",
                "input_sha256":evidence,"catalogue_ids":[524,5358],"indexed_proofs":wrappers,
                "generated_source_count":len(files),"generated_lean_bytes":sum(sizes.values()),
                "generated_sha256":files,"foundation_source_count":len(amounts),
                "foundation_lean_bytes":sum(f.stat().st_size for f in foundation.glob("*.lean")),
                "foundation_sha256":amounts,"used_actions_artifacts":False,"exit":0}
        (out/"git-source-recovery.json").write_text(json.dumps(report,indent=2)+"\n")
        print("Exact source identity for",len(files),"generated files (",sum(sizes.values()),"bytes ),",
              wrappers,"obstructions and",len(amounts),"foundation sources verified from Git alone.",flush=True)

if __name__=="__main__":
    main()
