"""Produce an unconditional finite classification pilot using literal local targets."""
from pathlib import Path
import argparse
import hashlib
import json
from nine_catalogue_lean import load_words, row_record, relabel, lean_array


def make(packet, output, base_input, parent=4):
    output.mkdir(parents=True, exist_ok=True)
    old = json.loads((packet / 'tables/cores-8.json').read_text())[parent]
    raw = load_words(packet / 'tables/extensions-9.u64.gz')[parent*256:(parent+1)*256]
    terminal = sorted(set(word for word in raw if word%4 != 2))
    terminal_index = {word: i for i, word in enumerate(terminal)}
    targets = sorted({relabel(9, old | (m << 28),
                [(word >> (2+4*i)) & 15 for i in range(9)])
        for m, word in enumerate(raw) if word%4 == 2})
    target_index = {mask: i for i, mask in enumerate(targets)}
    rows = [terminal_index[word] << 2 if word%4 != 2
            else row_record(8, old, m, word, target_index)
            for m, word in enumerate(raw)]
    assert targets and terminal and len(rows) == 256
    body = f'''namespace W868.NineCatalogue.LocalPilot

open W868.SevenFamily

def targets : Array Nat := {lean_array(targets)}
def table (i : Fin {len(targets)}) : Nat := targets[i.val]?.getD 0

def terminalWords : Array Nat := {lean_array(terminal)}
def terminal (i : Fin {len(terminal)}) : Nat := terminalWords[i.val]?.getD 0

def routes : Array Nat := {lean_array(rows)}

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem terminalsChecked : every {len(terminal)} (fun i =>
    terminalCheck true 8 {old} (terminalWords[i]?.getD 0)) = true := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rowsChecked : every 256 (fun m =>
    fastRowCheck 8 {old} m {len(targets)-1} {len(terminal)-1}
      table terminal (routes[m]?.getD 0)) = true := by rfl

theorem terminalValid (i : Fin {len(terminal)}) : TerminalValid true 8 {old} (terminal i) :=
  terminalCheck_sound (every_sound terminalsChecked i.val i.isLt)

theorem complete (m : Fin 256) : HasFour (extension 8 {old} m.val) ∨
    ThreeColourable (extension 8 {old} m.val) ∨
    ∃ i, Represents (bits (table i)) (extension 8 {old} m.val) := by
  have rows := fastRowCheck_sound (every_sound rowsChecked m.val m.isLt)
  rcases checked_fast_row terminalValid rows with four | three | representative
  · exact Or.inl four
  · exact Or.inr (Or.inl three.2)
  · exact Or.inr (Or.inr representative)

end W868.NineCatalogue.LocalPilot

#print axioms W868.NineCatalogue.LocalPilot.terminalsChecked
#print axioms W868.NineCatalogue.LocalPilot.rowsChecked
#print axioms W868.NineCatalogue.LocalPilot.complete
'''
    source = output / 'NineCatalogueLocalPilot.lean'
    source.write_text('module\nprelude\npublic import W868Draft.NineCatalogueBoolean\n\nset_option maxRecDepth 65536\n\n@[expose] public section\n\n' + body)
    combined = output / 'nine-boolean-local-pilot-web-input.txt'
    combined_base = base_input.read_text()
    combined_base = combined_base.replace('set_option warningAsError true', 'set_option warningAsError true\nset_option maxRecDepth 65536', 1)
    combined.write_text(combined_base + '\n' + body)
    result = {'parent_index': parent, 'parent_mask': old, 'transition_count': len(rows),
        'permutation_routes': sum(word%4 == 2 for word in raw), 'local_targets': targets,
        'source': str(source), 'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
        'combined': str(combined), 'combined_bytes': combined.stat().st_size,
        'combined_sha256': hashlib.sha256(combined.read_bytes()).hexdigest(),
        'generator': str(Path(__file__).resolve()),
        'generator_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'verification_status': 'Generated source; independent Lean verification pending',
        'dependencies': {
            str(path.resolve()): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in [Path(__file__).with_name('nine_catalogue_lean.py'), base_input,
                         packet / 'tables/cores-8.json', packet / 'tables/extensions-9.u64.gz']}}
    (output / 'local-pilot-manifest.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--base-input', type=Path, default=Path(__file__).with_name('nine-catalogue-boolean-web-input.txt'))
    parser.add_argument('--parent', type=int, default=4)
    arguments = parser.parse_args()
    make(arguments.packet, arguments.output, arguments.base_input, arguments.parent)
