"""Check the registered transport, the literal factorization and the exact consequences."""
from pathlib import Path
import hashlib
import json
import re
import shutil
import subprocess
import time

root = Path.cwd()
work = root / "formal"
out = root / "results" / "consequences"
out.mkdir(parents=True, exist_ok=True)
inputs = root / "statements" / "research/math-fleet/workers/w47/runs/a059958-verification"
expected = {
    "CanonicalTransport": {"transferRegistered"},
    "RecordConsequences": {"left_prime_factors", "right_prime_factors", "witness_factor_count",
      "maximum_through_witness", "all_higher_thresholds_exceed_witness", "wilson_at_twenty_three"}
}
done = []
for mod, required in expected.items():
    raw = (inputs / (mod+".lean")).read_bytes()
    assert all(word not in raw.split() for word in (b"sorry",b"admit",b"axiom",b"unsafe"))
    (work / (mod+".lean")).write_bytes(raw)
    (out / (mod+".lean")).write_bytes(raw)
    cmd = ["lake","env","lean","-j2","-M6500","-DwarningAsError=true","-o",mod+".olean",mod+".lean"]
    started = time.monotonic()
    p = subprocess.run(cmd,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log = p.stdout.decode("utf-8",errors="replace")
    (out/(mod+".log")).write_bytes(p.stdout)
    receipt = {"source_sha256":hashlib.sha256(raw).hexdigest(),"command":cmd,
               "module":mod,"exit":p.returncode,"seconds":round(time.monotonic()-started,3),
               "stdout":log}
    done.append(receipt)
    (out/"receipts.json").write_text(json.dumps(done,indent=2)+"\n",encoding="utf-8")
    print(mod,p.returncode,log,flush=True)
    if p.returncode: raise SystemExit(p.returncode)
    assert "sorryAx" not in log
    seen = set()
    for line in log.splitlines():
        m = re.search(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)",line)
        if m:
            if m[2]:
                assert {s.strip() for s in m[2].split(",")} <= {"propext","Classical.choice","Quot.sound"}
            seen.add(m[1].split(".")[-1])
    assert required <= seen,(required,seen)
    shutil.copyfile(work/(mod+".olean"),out/(mod+".olean"))
