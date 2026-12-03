"""Repeat the mathematical replay and inspect the new finite-certificate structure."""

import ast
import hashlib
import json
import math
import re
import sys
from pathlib import Path

import numpy as np
from sympy import isprime

import independent_replay as replay


def main():
    source, expected = Path(sys.argv[1]), sys.argv[2]
    data = source.read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected
    manifest_data = (replay.ROOT / "dense/production503-v2/config.json").read_bytes()
    manifest_sha = hashlib.sha256(manifest_data).hexdigest()
    assert manifest_sha == "ab60af933876c2b0a1bdf4c9d40fca70460922f043792dd44b615f74f913f802"
    manifest = json.loads(manifest_data)
    assert manifest["assembled_sha256"] == expected
    assert manifest["assembled_bytes_with_single_import"] == len(data)
    parts = []
    for record in manifest["full_parts"]:
        part = (replay.ROOT / record["name"]).read_bytes()
        assert hashlib.sha256(part).hexdigest() == record["sha256"] and len(part) == record["bytes"]
        parts.append(part)
    assert data == b"import OMAReductions.R_oeis_a185046_R2\n\n" + b"\n\n".join(parts)
    replay.SOURCE = data.decode()
    text = replay.SOURCE
    assert re.findall(r"^import\s+(\S+)", text, re.M) == ["OMAReductions.R_oeis_a185046_R2"]
    assert re.findall(r"^theorem OMA\.solution\s*:\s*([^\n:]+) :=", text, re.M) == ["OMA.R_oeis_a185046_R2.H1"]
    assert not re.search(r"\b(sorry|admit|axiom|axioms|unsafe|trustCompiler|native_decide|extern|implemented_by|elab|macro|run_tac|ofReduceBool|sorryAx)\b", text)
    assert sorted(set(re.findall(r"^set_option (\S+)", text, re.M))) == ["maxHeartbeats", "maxRecDepth"]
    primetable = [int(w,16) for w in replay.select_tree(replay.definition("primeWord"), range(13))]
    dictionary = [(primetable[r//32] >> (14*(r%32))) % 16384 for r in range(409)]
    assert len(set(dictionary)) == len(dictionary)
    assert all(509 <= p <= 12097 and p%2 == 1 and isprime(p) and math.gcd(p,math.factorial(111)) == 1 for p in dictionary)
    assert all(((primetable[12] >> (14*pos)) % 16384) == 0 for pos in range(25,32))
    assert replay.definition("rankCount").splitlines()[0] == "409"
    assert replay.definition("pOf").splitlines()[0] == "primeAt ((w / 2048 - 1) % rankCount)"
    # Prove that the new modulo operation leaves every actual encoded rank intact.
    all_ranks = set()
    for chunk in replay.select_tree(replay.definition("pieces"), range(39)):
        for word in ast.literal_eval(replay.definition(chunk)):
            while word > 1:
                _, word = replay.read_code(word,[5,6,7,8,11])
                rank, word = replay.read_code(word,[4,5,6,7,8])
                assert rank < 409
                all_ranks.add(rank)
    assert all_ranks == set(range(409))

    sparse_checks = [tuple(map(int, row)) for row in re.findall(
        r"^private noncomputable def b(\d+) : Checked \(scan blockOK (\d+) (\d+)\)", text, re.M
    )]
    assert sparse_checks == [(k,k,min(8,1221-k)) for k in range(0,1221,8)]
    section_checks = [tuple(map(int, row)) for row in re.findall(
        r"^private noncomputable def g(\d+) : Checked \(scan sectionOK (\d+) (\d+)\)", text, re.M
    )]
    assert section_checks == [(s,s,1) for s in range(64)]
    dense_checks = [tuple(map(int, row)) for row in re.findall(
        r"^private noncomputable def dc(\d+) : coveredBlock (\d+) \(otherMask (\d+)\) = true := by decide \+kernel$", text, re.M
    )]
    assert dense_checks == [(k, k*32768, k*32768) for k in range(77)]
    uses = [tuple(map(int, row)) for row in re.findall(r"exact atBlock b (\d+) \(by omega\) dc(\d+)", text)]
    assert uses == [(k,k) for k in range(77)]

    dense, counts = replay.replay_dense()
    sparse, counts_sparse = replay.replay_sparse()
    cubes = np.zeros(replay.SIZE,dtype=np.bool_)
    for c in range(1,170,2):
        cubes[(c**3-1)//2] = True
    assert np.all(cubes | dense | sparse)
    assert not np.any((cubes | dense) & sparse)
    result = dict(sha256=expected, bytes=len(data), manifest_sha256=manifest_sha, dictionary_covered=len(all_ranks), modulo_changed_ranks=0,
                  sparse_checks=len(sparse_checks), wheel_checks=len(section_checks), dense_checks=len(dense_checks),
                  dense_bits=int(dense.sum()), cubes=int(cubes.sum()), dense_cubes=int((dense&cubes).sum()),
                  sparse=counts_sparse, odd_indices=replay.SIZE, noncubes=replay.SIZE-int(cubes.sum()), uncovered=0,
                  max_padded_m=2*1221*2048-1, min_p_cubed=509**3, max_p_cubed=12097**3,
                  final_length=replay.SIZE%replay.WIDTH, dense_per_block=counts)
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()
