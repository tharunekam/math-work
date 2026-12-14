#!/usr/bin/env python3
"""Generate independent literal contracts from the immutable original H3 prefix."""
import argparse
import hashlib
import json
import re
from pathlib import Path

NS = 'E1052H3B3e8.PrunedPackingContract'
TABLES = ['ordinary' + str(i) for i in range(22)] + ['sixHoles0', 'sixHoles1']
COUNTS = [40] * 21 + [9, 40, 33]


def metadata(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def build(original):
    if metadata(original) != {
        'bytes': 497795,
        'sha256': '7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613',
        'git_blob': '8f690ba8a34af414d2b38a0914639c00fdacd6bc',
    }:
        raise RuntimeError('original prefix binding')
    source = original.decode('utf-8')
    text = '''import H3PrunedPackingB3e8

/-!
# Original contracts for a conditional E1052 prefix

This verification module checks the canonical conditional H3 type, the original
row obligations and counts, and all original literal certificate tables.
It supplies no concrete row closures and does not assert a complete H3 proof.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace E1052H3B3e8.PrunedPackingContract

theorem exact_registered_contract :
    _root_.WitegRejectedCover.RowsClosed →
      _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3 :=
  @_root_.WitegRejectedCover.registered_of_rows

theorem rows_closed_definition : _root_.WitegRejectedCover.RowsClosed =
    ((∀ w ∈ _root_.WitegRejectedCover.ordinaryRows,
      (_root_.WitegForest.searchMode w 53 .ordinary).unresolved = 0) ∧
     (∀ w ∈ _root_.WitegRejectedCover.sixHoleRows,
      (_root_.WitegForest.searchMode w 53 .sixHoles).unresolved = 0)) := rfl

theorem original_row_counts :
    _root_.WitegRejectedCover.ordinaryRows.length = 849 ∧
    _root_.WitegRejectedCover.sixHoleRows.length = 73 :=
  _root_.WitegRejectedCover.row_counts

'''
    records = []
    previous = -1
    for name, count in zip(TABLES, COUNTS):
        marker = 'def ' + name + ' : List Nat := ['
        if source.count(marker) != 1:
            raise RuntimeError('one original table ' + name)
        first = source.index(marker) + len(marker)
        last = source.index(']', first)
        if first <= previous:
            raise RuntimeError('original table order')
        previous = last
        body = source[first:last]
        literals = body.split(',\n')
        if len(literals) != count or not all(re.fullmatch(r'0x[0-9a-f]+', v) for v in literals):
            raise RuntimeError('original literal body ' + name)
        text += ('theorem ' + name + '_literal :\n'
                 '    _root_.WitegNumericInstructions.' + name + ' = ([' + body + '] : List Nat) := by\n'
                 '  decide +kernel\n\n')
        records.append({'name': name, 'count': count, 'literal_body': metadata(body.encode())})
    text += 'end ' + NS + '\n\n'
    audit = ['exact_registered_contract', 'rows_closed_definition', 'original_row_counts']
    audit += [name + '_literal' for name in TABLES]
    for name in audit:
        text += '#print axioms ' + NS + '.' + name + '\n'
    return text.encode(), records, [NS + '.' + name for name in audit]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", required=True)
    parser.add_argument("--output")
    parser.add_argument("--manifest")
    args = parser.parse_args()
    original = Path(args.original)
    if not original.is_file() or original.is_symlink():
        raise RuntimeError("regular original source file required")
    raw = original.read_bytes()
    data, records, audit = build(raw)
    report = {"schema": "e1052-pruned-packing-literal-contract-source-v1",
              "session_id": "sess-20261214-0606-b3e8",
              "status": "SOURCE_PREPARED_LEAN_GATE_PENDING",
              "original_prefix": metadata(raw), "contract": metadata(data),
              "literal_scalar_count": sum(COUNTS), "table_count": len(TABLES),
              "axiom_report_names": audit, "tables": records,
              "conditional_RowsClosed_assumption_retained": True,
              "proof_commands_executed": 0, "full_H3_proof": False}
    if args.output:
        Path(args.output).write_bytes(data)
    if args.manifest:
        Path(args.manifest).write_bytes((json.dumps(report, indent=2, sort_keys=True) + "\n").encode())
    print(json.dumps(report, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
