"""Ask Lean's ordinary kernel to compare every shortened tape piece with its selected rank list."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def main():
    rank_file, stage, lean=Path(sys.argv[1]),Path(sys.argv[2]).resolve(),sys.argv[3]
    ranks=json.loads(rank_file.read_bytes())
    if len(ranks)!=147 or any(len(piece)>240 or any(not 0<=k<8779 for k in piece) for piece in ranks):
        raise ValueError("Unexpected original geometric rank ranges")
    env=dict(os.environ,LEAN_PATH=str(stage))
    def one(group):
        name=f"RankGroup{group:02}"
        proofs=["import Combined\n"]
        for i in range(group*10,min(group*10+10,len(ranks))):
            rhs="["+",".join(map(str,ranks[i]))+"]"
            proofs.append(f"set_option maxRecDepth 20000 in\nexample : W40RiceTape.piece {i} = {rhs} := by decide +kernel\n")
        src="".join(proofs)
        (stage/(name+".lean")).write_text(src)
        cmd=[lean,"-j1","-o",name+".olean",name+".lean"]
        start=time.monotonic()
        p=subprocess.run(cmd,cwd=stage,env=env,text=True,capture_output=True)
        rec={"name":name,"seconds":round(time.monotonic()-start,3),"exit":p.returncode,"command":cmd[1:],
             "stdout":p.stdout,"stderr":p.stderr,"source_sha256":sha256(src.encode()).hexdigest()}
        if p.returncode or p.stderr or p.stdout:
            raise ValueError(json.dumps(rec))
        rec["object_sha256"]=sha256((stage/(name+".olean")).read_bytes()).hexdigest()
        return rec
    with ThreadPoolExecutor(max_workers=2) as pool:
        records=list(pool.map(one,range((len(ranks)+9)//10)))
    board=json.loads((stage/"combined-verification.json").read_bytes())
    count=sum(map(len,ranks))
    if board["row_visits"]!=count or board["engine"]!="specialized":
        raise ValueError("Rank count disagrees with the terminal board check")
    receipt={"candidate_sha256":board["source_sha256"],"candidate_bytes":board["source_bytes"],"run":os.environ["GITHUB_RUN_ID"],
             "head":os.environ["GITHUB_SHA"],"rank_visits":count,"worlds":17329,"piece_count":len(ranks),"records":records,
             "kernel_seconds":round(sum(r["seconds"] for r in records),3),"board":board}
    (stage/"verified-ranks.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print("W40_SHORTER_KERNEL="+json.dumps(receipt,separators=(",",":")),flush=True)


if __name__=="__main__":
    main()
