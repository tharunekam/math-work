"""Regenerate the W140 bounded proof, including its reordered, source-replayed certificate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

EXPLANATION = """\
/- The 16 ordered points give 560 triple colors. If the four finite outcomes all fail,
the packet constraints, monochromatic-chain bounds, endpoint conditions and seven fixed
signs give 35,751 clauses. The refutation uses 5,438 of these clauses.

The numerical tables identify the exact earlier clauses used by each of 8,339 derived
rows. Resolution checks at most 128 consecutive rows at a time. Each row reused by a
later group is verified by the group that produces it. The last row is empty. -/

"""

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--worker",type=Path,default=Path(__file__).resolve().parents[3])
    for flag in ("w93","parent","lrat-check","output","audit"):
        p.add_argument("--"+flag,required=True,type=Path)
    args=p.parse_args()
    here=Path(__file__).resolve().parent
    worker=args.worker.resolve()
    cert=worker/"certificate"
    alternatives=worker/"alternatives"
    exact=alternatives/"pure-resolution/reproduce"
    blocks=alternatives/"resolution-blocks/reproduce"
    magnitude=alternatives/"resolution-blocks-256/reproduce"
    pool=alternatives/"rule-pool-8/reproduce"
    env=dict(os.environ,PYTHONPATH=os.pathsep.join(map(str,[pool,exact])),
             W140_EXACT_TOOLS=str(exact),W140_BLOCK_TOOLS=str(blocks),
             W140_REFERENCE_VALIDATOR=str(exact/"validate.py"),PYTHONDONTWRITEBYTECODE="1")
    def run(script,*parameters,stdout=None):
        subprocess.run([sys.executable,str(script),*map(str,parameters)],check=True,env=env,stdout=stdout)
    with tempfile.TemporaryDirectory() as workdir:
        d=Path(workdir)
        cnf=d/"input.cnf";trace=d/"reordered.lrat.gz"
        with cnf.open("wb") as dst:run(cert/"geometric_cnf.py",stdout=dst)
        run(here/"topology.py",cert/"probing/seed18.lrat.gz","--mode","fraction","--window",128,"--output",trace)
        run(cert/"render_w140.py",trace,d/"explicit.lean","--w93",args.w93.resolve(),"--parent",args.parent.resolve())
        run(exact/"extract_bases.py",pool,cnf,trace,d/"base.lean")
        run(exact/"encode.py",trace,d/"parents.lean","--group",8)
        run(exact/"assemble_pure.py",d/"explicit.lean",d/"base.lean",d/"parents.lean",exact/"W134ResolutionCorrected.lean",
            exact/"W140PureReplay.lean.in",d/"complete.lean")
        run(blocks/"make_pure_blocks.py",d/"complete.lean",cnf,trace,blocks/"Blocks.lean.in",d/"bounded.lean","--group",128)
        run(blocks/"fast_prefix.py",d/"bounded.lean",d/"masks.lean")
        run(magnitude/"make_gap.py",d/"masks.lean",d/"gaps.lean")
        run(here/"clean_bridge.py",d/"gaps.lean",d/"clean.lean")
        text=(d/"clean.lean").read_text()
        if text.count("namespace W93Sem\n") != 1:
            raise ValueError("expected geometric certificate header")
        target=d/"solution.lean"
        target.write_text(text.replace("namespace W93Sem\n",EXPLANATION+"namespace W93Sem\n"))
        run(here/"base_offsets.py",target,d/"frames.lean")
        target=d/"fast.lean"
        run(here/"modular.py",d/"frames.lean",target)
        if hashlib.sha256(target.read_bytes()).hexdigest() != "8fc4aca775583640bf84be134e0642955fd630fe38fe60cbb35ef90ae1337f4d":
            raise ValueError("final source differs from the verified modular-index candidate")
        receipt=d/"direct.json"
        with receipt.open("wb") as dst:
            run(here/"verify_fast.py",target,cnf,trace,args.lrat_check.resolve(),magnitude/"read_gap.py",
                "--pool",pool,"--exact",exact,"--blocks",blocks,stdout=dst)
        result=json.loads(receipt.read_text())
        if not (result["all_local_replays_checked"] and result["checker_exit"]==0
                and result["final_empty"] and result["max_block_rows"]==128):
            raise ValueError("replay did not verify this bounded certificate")
        args.output.write_bytes(target.read_bytes())
        args.audit.write_bytes(receipt.read_bytes())
        print(hashlib.sha256(target.read_bytes()).hexdigest(),target.stat().st_size)

if __name__=="__main__":
    main()
