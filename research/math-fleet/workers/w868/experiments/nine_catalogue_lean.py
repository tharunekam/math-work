"""Emit kernel-replayable representative coverage from the frozen extension tables.

The route encoding retains the concrete destination index and both directions of
an explicit permutation. Every emitted route is independently checked against
the source mask before Lean emission. The finite checks use ordinary kernel
reduction. The source data are never treated as already proved.
"""
import argparse
from array import array
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys


def bit(i, j):
    a, b = sorted((i, j))
    return 1 << (b * (b - 1) // 2 + a)


def edge(mask, i, j):
    return i != j and bool(mask & bit(i, j))


def relabel(n, mask, permutation):
    return sum(bit(i, j) for j in range(n) for i in range(j)
               if edge(mask, permutation[i], permutation[j]))


def load_words(path):
    words = array('Q')
    with gzip.open(path, 'rb') as handle:
        words.frombytes(handle.read())
    if sys.byteorder != 'little':
        words.byteswap()
    return words


def lean_array(values):
    return '#[' + ','.join(map(str, values)) + ']'


def pack(values, width, group=16):
    assert all(0 <= value < (1 << width) for value in values)
    return [sum(value << (width * j) for j, value in enumerate(values[i:i + group]))
            for i in range(0, len(values), group)]


def module(path, name, imports, body, reports=()):
    text = '\n'.join(['module', 'prelude',
        *('public import W868Draft.' + item for item in imports), '',
        *(['set_option maxRecDepth 65536', ''] if reports else []),
        '@[expose] public section', 'namespace W868.NineCatalogue', '', body.rstrip(), '',
        'end W868.NineCatalogue', '',
        *('#print axioms W868.NineCatalogue.' + item for item in reports), ''])
    (path / (name + '.lean')).write_text(text)


def row_record(n, old, neighbours, encoded, destinations):
    mask = old | (neighbours << (n * (n - 1) // 2))
    tag = encoded % 4
    payload = encoded >> 2
    if tag == 0:
        vertices = [(payload >> (4 * i)) & 15 for i in range(3)] + [n]
        assert all(0 <= i <= n for i in vertices)
        assert all(edge(mask, vertices[i], vertices[j]) for j in range(4) for i in range(j))
        return encoded
    if tag == 1:
        colours = [(payload >> (2 * i)) & 3 for i in range(n + 1)]
        assert max(colours) < 3
        assert all(not edge(mask, i, j) or colours[i] != colours[j]
                   for j in range(n + 1) for i in range(j))
        return encoded
    assert tag == 2
    permutation = [(payload >> (4 * i)) & 15 for i in range(n + 1)]
    assert sorted(permutation) == list(range(n + 1))
    target_mask = relabel(n + 1, mask, permutation)
    target = destinations[target_mask]
    inverse = [permutation.index(i) for i in range(n + 1)]
    inverse_code = sum(v << (4 * i) for i, v in enumerate(inverse))
    assert target < 16384 and payload < (1 << 36) and inverse_code < (1 << 36)
    return 2 | (target << 2) | (payload << 16) | (inverse_code << 52)


def make_data(packet, output):
    with gzip.open(packet / 'seven-colouring-family.json.gz', 'rt') as handle:
        seven = json.load(handle)
    tables = {7: [mask for mask, row in zip(seven['levels'][7], seven['witnesses'])
                  if 'four' not in row]}
    tables.update({n: json.loads((packet / 'tables' / f'cores-{n}.json').read_text()) for n in (8, 9)})
    definitions = []
    for n, table in tables.items():
        assert table == sorted(set(table))
        width = n * (n - 1) // 2
        definitions += [f'def numbers{n} : Array Nat := {lean_array(pack(table, width))}', '',
            f'def table{n} (k : Fin {len(table)}) : Nat :=',
            f'  (numbers{n}[k.val / 16]?.getD 0 >>> ({width} * (k.val % 16))) % {1 << width}', '']
    module(output, 'NineCatalogueData', ['NineCatalogueRows'], '\n'.join(definitions))
    return seven, tables


def emit_pilot(packet, output, tables, order, parent, count):
    old_order = order - 1
    parents = tables[old_order]
    target = tables[order]
    dest = {mask: i for i, mask in enumerate(target)}
    records = load_words(packet / 'tables' / f'extensions-{order}.u64.gz')
    width = 1 << old_order
    assert len(records) == len(parents) * width
    if parent is None:
        # All three tags occur in this pilot when available.
        parent = max(range(len(parents)), key=lambda k:
            len(set(x % 4 for x in records[k * width:(k + 1) * width])))
    raw = records[parent * width:(parent + 1) * width]
    row = [row_record(old_order, parents[parent], m, code, dest) for m, code in enumerate(raw)]
    if count is None:
        count = width
    assert 0 < count <= width
    row = row[:count]
    name = f'NineCataloguePilot{order}'
    check = 'true' if order == 9 else 'false'
    body = f'''def pilotRoutes{order} : Array Nat := {lean_array(row)}

def pilotRoute{order} (m : Fin {count}) : Nat := pilotRoutes{order}[m.val]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem pilot{order} : ∀ m : Fin {count}, RowOK {check} {old_order} {parents[parent]} m.val {len(target) - 1}
    table{order} (pilotRoute{order} m) := by decide
'''
    module(output, name, ['NineCatalogueData'], body, [f'pilot{order}'])
    return {'order': order, 'parent_index': parent, 'parent_mask': parents[parent],
            'rows': count, 'full_row_count': width, 'tags': dict(Counter(x % 4 for x in row)),
            'source': str(output / (name + '.lean'))}


def emit_cached_pilot(packet, output, tables, parent, count=None):
    order = 9
    n = 8
    parents = tables[n]
    target = tables[order]
    destinations = {mask: i for i, mask in enumerate(target)}
    records = load_words(packet / 'tables' / 'extensions-9.u64.gz')
    width = 1 << n
    raw = records[parent * width:(parent + 1) * width]
    terminals = sorted(set(code for code in raw if code % 4 != 2))
    assert terminals
    terminal_index = {word: i for i, word in enumerate(terminals)}
    routes = [terminal_index[code] << 2 if code % 4 != 2
              else row_record(n, parents[parent], m, code, destinations)
              for m, code in enumerate(raw)]
    count = width if count is None else count
    assert 0 < count <= width
    routes = routes[:count]
    body = f"""def pilotTerminals : Array Nat := {lean_array(terminals)}

def pilotTerminal (t : Fin {len(terminals)}) : Nat := pilotTerminals[t.val]?.getD 0

def pilotFastRoutes : Array Nat := {lean_array(routes)}

def pilotFastRoute (m : Fin {count}) : Nat := pilotFastRoutes[m.val]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem pilotTerminalsValid : ∀ t : Fin {len(terminals)}, TerminalValid true {n} {parents[parent]}
    (pilotTerminal t) := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem pilotFastChecked : ∀ m : Fin {count}, FastRowOK {n} {parents[parent]} m.val {len(target)-1}
    {len(terminals)-1} table9 pilotTerminal (pilotFastRoute m) := by decide

theorem pilotFastComplete (m : Fin {count}) :
    HasFour (extension {n} {parents[parent]} m.val) ∨
      ThreeColourable (extension {n} {parents[parent]} m.val) ∨
      ∃ k, Represents (bits (table9 k)) (extension {n} {parents[parent]} m.val) := by
  rcases checked_fast_row pilotTerminalsValid (pilotFastChecked m) with four | three | representative
  · exact Or.inl four
  · exact Or.inr (Or.inl three.2)
  · exact Or.inr (Or.inr representative)
"""
    module(output, 'NineCatalogueFastPilot9', ['NineCatalogueData', 'NineCatalogueCached'],
           'open W868.SevenFamily\n\n' + body,
           ['pilotTerminalsValid', 'pilotFastChecked', 'pilotFastComplete'])
    bool_data = f'''def boolPilotTerminals : Array Nat := {lean_array(terminals)}

def boolPilotTerminal (t : Fin {len(terminals)}) : Nat := boolPilotTerminals[t.val]?.getD 0

def boolPilotRoutes : Array Nat := {lean_array(routes)}
'''
    module(output, 'NineCatalogueBooleanPilotData', ['NineCatalogueData'], bool_data)
    bool_body = f'''set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem boolPilotTerminalsChecked : every {len(terminals)} (fun i =>
    terminalCheck true {n} {parents[parent]} (boolPilotTerminals[i]?.getD 0)) = true := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem boolPilotRowsChecked : every {count} (fun m =>
    fastRowCheck {n} {parents[parent]} m {len(target)-1} {len(terminals)-1}
      table9 boolPilotTerminal (boolPilotRoutes[m]?.getD 0)) = true := by rfl

theorem boolPilotTerminalValid (t : Fin {len(terminals)}) :
    TerminalValid true {n} {parents[parent]} (boolPilotTerminal t) :=
  terminalCheck_sound (every_sound boolPilotTerminalsChecked t.val t.isLt)

theorem boolPilotComplete (m : Fin {count}) :
    HasFour (extension {n} {parents[parent]} m.val) ∨
      ThreeColourable (extension {n} {parents[parent]} m.val) ∨
      ∃ k, Represents (bits (table9 k)) (extension {n} {parents[parent]} m.val) := by
  have rows := fastRowCheck_sound (every_sound boolPilotRowsChecked m.val m.isLt)
  rcases checked_fast_row boolPilotTerminalValid rows with four | three | representative
  · exact Or.inl four
  · exact Or.inr (Or.inl three.2)
  · exact Or.inr (Or.inr representative)
'''
    module(output, 'NineCatalogueBooleanPilot', ['NineCatalogueBooleanPilotData', 'NineCatalogueBoolean'],
           'open W868.SevenFamily\n\n' + bool_body,
           ['boolPilotTerminalsChecked', 'boolPilotRowsChecked', 'boolPilotComplete'])
    return {'parent_index': parent, 'parent_mask': parents[parent],
            'terminals': len(terminals), 'rows': count}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--pilot-order', type=int, choices=[8, 9], default=9)
    parser.add_argument('--pilot-parent', type=int)
    parser.add_argument('--pilot-count', type=int)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('run with Python assertion checks enabled')
    args.output.mkdir(parents=True, exist_ok=True)
    _, tables = make_data(args.packet, args.output)
    result = emit_pilot(args.packet, args.output, tables, args.pilot_order,
                        args.pilot_parent, args.pilot_count)
    if args.pilot_order == 9:
        result['cached'] = emit_cached_pilot(args.packet, args.output, tables, result['parent_index'], args.pilot_count)
    result['input_sha256'] = {str(p.relative_to(args.packet)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in [args.packet / 'seven-colouring-family.json.gz',
                  *(args.packet / 'tables' / f'cores-{n}.json' for n in (8, 9)),
                  args.packet / 'tables' / f'extensions-{args.pilot_order}.u64.gz']}
    result['output_sha256'] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in args.output.glob('*.lean')}
    (args.output / 'pilot-manifest.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
