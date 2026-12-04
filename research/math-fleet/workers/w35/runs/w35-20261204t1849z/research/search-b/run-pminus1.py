#!/usr/bin/env python3
"""Persist the inputs and output of exact GMP p-1 discovery runs."""
import json
from pathlib import Path
import subprocess
import sys

from search import QS, log, record_witness

HERE = Path(__file__).resolve().parent
bound1 = int(sys.argv[1]) if len(sys.argv) > 1 else 50000
bound2 = int(sys.argv[2]) if len(sys.argv) > 2 else 1000000
base = int(sys.argv[3]) if len(sys.argv) > 3 else 3
for q in QS:
    if (HERE / ("witness-" + str(q) + ".json")).exists():
        continue
    data = json.loads((HERE / ("factordb-" + str(q) + ".json")).read_text())
    for i, (decimal, multiplicity) in enumerate(data["factors"]):
        if len(decimal) < 100:
            continue
        n = int(decimal)
        number_path = HERE / f"cofactor-{q}-{i}.txt"
        number_path.write_text(decimal + "\n")
        command = [str(HERE / "pminus1"), str(q), str(number_path), str(bound1), str(bound2), str(base)]
        log({"event": "pminus1_command", "q": q, "cofactor_index": i, "command": command})
        with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as process:
            for line in process.stdout:
                event = json.loads(line)
                event.update({"method": "pminus1", "cofactor_index": i})
                log(event)
                if event["event"] == "factor":
                    r = int(event["factor"])
                    assert n % r == 0
                    for candidate in (r, n // r):
                        if candidate <= 1:
                            continue
                        valid = pow(2, 2*q, candidate) == candidate - 1
                        log({"event": "pminus1_candidate_check", "q": q,
                             "digits": len(str(candidate)), "r_mod_3": candidate % 3,
                             "r_mod_5": candidate % 5, "pow_ok": valid,
                             "r": candidate if candidate.bit_length() < 1000 else "large_in_factor_record"})
                        if valid and candidate % 3 == 2 and candidate % 5 != 0:
                            t, remainder = divmod(candidate - 1, 4*q)
                            assert remainder == 0
                            record_witness(q, t, candidate)
            result = process.wait()
        log({"event": "pminus1_exit", "q": q, "cofactor_index": i, "exit_code": result})
        if (HERE / ("witness-" + str(q) + ".json")).exists():
            break
