"""Check every six-point implication separately with the C LRAT verifier."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

from conditioned import candidates, instance, local_rup


def verify(checker):
    variables, rows = instance()
    table = candidates()
    deductions, missing = local_rup(variables, rows, table)
    if missing:
        raise ValueError("missing local refutations")
    encoded = []
    for clause, reasons in deductions.items():
        # The negated conclusion gives initial units; all other initial
        # clauses are exactly the indicated geometric antecedents.
        givens = [(-lit,) for lit in clause] + [rows[i-1][1] for i in reasons]
        length = len(givens)
        cnf = f"p cnf {len(variables)} {length}\n" + "".join(
            " ".join(map(str, row)) + " 0\n" for row in givens)
        proof = f"{length+1} 0 " + " ".join(map(str, range(1,length+1))) + " 0\n"
        fds = [os.memfd_create(name, 0) for name in ("clause.cnf","clause.lrat")]
        try:
            for fd, data in zip(fds, (cnf, proof)):
                os.write(fd, data.encode())
                os.lseek(fd, 0, os.SEEK_SET)
            result = subprocess.run([checker, *(f"/proc/self/fd/{fd}" for fd in fds)],
                                    pass_fds=fds, capture_output=True)
            if result.returncode != 0 or b"c VERIFIED" not in result.stdout:
                raise ValueError((clause, reasons, result.stdout, result.stderr))
        finally:
            for fd in fds:
                os.close(fd)
        encoded.append({"literals": clause, "original_clause_ids": reasons, "scope": table[clause]})
    payload = json.dumps(encoded, separators=(",", ":")).encode()
    return {"checker_sha256": sha256(Path(checker).read_bytes()).hexdigest(),
            "method": "one complete empty-clause refutation per implication",
            "verified": len(encoded), "clause_lengths": dict(Counter(map(len, deductions))),
            "total_original_hints": sum(map(len, deductions.values())),
            "all_derivations_sha256": sha256(payload).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker")
    print(json.dumps(verify(parser.parse_args().checker), indent=2))
