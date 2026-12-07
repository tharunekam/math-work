"""Generate the exact filter from all order-seven graphs to K4-free representatives.

Every input witness is checked before emission. The resulting Lean theorem
checks the packed records by kernel reduction and proves the table transfer.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from nine_catalogue_lean import edge, lean_array, module, pack


def generate(certificate_path, output):
    with gzip.open(certificate_path, 'rt') as handle:
        certificate = json.load(handle)
    source = certificate['levels'][7]
    witnesses = certificate['witnesses']
    assert len(source) == len(witnesses) == 1044
    targets = [mask for mask, witness in zip(source, witnesses) if 'four' not in witness]
    assert targets == sorted(set(targets)) and len(targets) == 685
    target_indices = {mask: index for index, mask in enumerate(targets)}
    records = []
    for mask, witness in zip(source, witnesses):
        if 'four' in witness:
            vertices = witness['four']
            assert len(vertices) == 4 and all(0 <= vertex < 7 for vertex in vertices)
            assert all(edge(mask, vertices[i], vertices[j]) for j in range(4) for i in range(j))
            records.append(sum(vertex << (4 * position + 2)
                               for position, vertex in enumerate(vertices)))
        else:
            records.append(2 | (target_indices[mask] << 2))
    body = f'''open W868.SevenFamily

def sevenFilterRecords : Array Nat := {lean_array(pack(records,18))}

def sevenFilterRecord (i : Nat) : Nat :=
  (sevenFilterRecords[i/16]?.getD 0 >>> (18*(i%16))) % 262144

def sevenAllIndex (i : Nat) : Fin 1044 := ⟨i%1044,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sevenFilterChecked : every 1044 (fun i => filterCheck 6
    (W868.SevenFamily.table7 (sevenAllIndex i)) 684 table7 (sevenFilterRecord i)) = true := by rfl

theorem sevenFilterRow (k : Fin 1044) :
    HasFour (bits (n := 7) (W868.SevenFamily.table7 k)) ∨
      ∃ j, table7 j = W868.SevenFamily.table7 k := by
  have equal : sevenAllIndex k.val = k := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt k.isLt
  have row := filterCheck_sound (every_sound sevenFilterChecked k.val k.isLt)
  rw [equal] at row
  exact checked_filter row

theorem filteredSevenCoverage (coverage : Covers 7 1044 W868.SevenFamily.table7) :
    CoversFree 7 685 table7 := filter_coverage coverage sevenFilterRow
'''
    output.mkdir(parents=True, exist_ok=True)
    module(output, 'NineCatalogueSevenFilter',
           ['NineCatalogueData', 'SevenCatalogueData', 'NineCatalogueFilterBoolean'],
           body, ['sevenFilterChecked', 'filteredSevenCoverage'])
    path = output / 'NineCatalogueSevenFilter.lean'
    manifest = {
        'input': str(certificate_path.resolve()),
        'input_sha256': hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
        'source': str(path.resolve()),
        'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
        'source_bytes': path.stat().st_size,
        'all_graphs': len(source),
        'four_clique_witnesses': len(source) - len(targets),
        'retained_graphs': len(targets),
        'verification_status': 'Generated source; independent Lean verification pending',
    }
    (output / 'seven-filter-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print(json.dumps(manifest, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('assertion checks must be enabled')
    generate(args.certificate, args.output)


if __name__ == '__main__':
    main()
