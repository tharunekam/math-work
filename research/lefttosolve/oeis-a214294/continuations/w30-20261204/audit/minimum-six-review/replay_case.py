"""Independently replay the positive-hint LRAT in a downloaded m6 case archive."""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
from zipfile import ZipFile


def replay(formula, proof):
    rows = iter(formula.splitlines())
    tag, kind, variables, clause_count = next(rows).split()
    assert (tag, kind) == (b"p", b"cnf")
    variables, clause_count = int(variables), int(clause_count)
    clauses = {}
    for number, row in enumerate(rows, 1):
        clause = list(map(int, row.split()))
        assert clause.pop() == 0 and all(0 < abs(x) <= variables for x in clause)
        clauses[number] = clause
    assert len(clauses) == clause_count
    last, additions, empties = clause_count, 0, 0
    for row in proof.splitlines():
        record = list(map(int, row.split()))
        number = record[0]
        assert number > last
        last = number
        boundary = record.index(0, 1)
        clause, hints = record[1:boundary], record[boundary+1:-1]
        assert record[-1] == 0 and hints
        assigned = {-x for x in clause}
        assert all(0 < abs(x) <= variables and -x not in assigned for x in assigned)
        for index, hint in enumerate(hints):
            antecedent = clauses[hint]
            assert all(x not in assigned for x in antecedent)
            unset = [x for x in antecedent if -x not in assigned]
            if index + 1 == len(hints):
                assert not unset
            else:
                assert len(unset) == 1
                assigned.add(unset[0])
        clauses[number] = clause
        additions += 1
        empties += not clause
    assert empties
    return additions, empties


def verify(path):
    with ZipFile(path) as archive:
        result = json.loads(archive.read("result.json"))
        formula = lzma.decompress(archive.read("case.cnf.xz"))
        compressed = archive.read("trim.lrat.xz")
    assert result["status"] == "CHECKED_BRANCH_UNSAT" and result["solver_exit"] == 20
    assert sha256(formula).hexdigest() == result["cnf_sha256"] == result["trim"]["cnf_sha256"]
    assert sha256(compressed).hexdigest() == result["trim_xz_sha256"]
    proof = lzma.decompress(compressed)
    assert sha256(proof).hexdigest() == result["trim"]["proof_sha256"]
    added, empty = replay(formula, proof)
    assert added == result["checker"]["derived"] and result["checker"]["empty"]
    print(json.dumps({"case":result["case"], "cnf_sha256":result["cnf_sha256"],
                      "proof_sha256":result["trim"]["proof_sha256"], "derived":added, "empty":empty}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("case_zip", type=Path)
    verify(parser.parse_args().case_zip)
