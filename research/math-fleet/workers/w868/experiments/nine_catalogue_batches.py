"""Emit parent batches proving coverage of the frozen order-eight or order-nine catalogue.

Each parent has a small local destination table. Its verified index map embeds
that table into the frozen global table. Terminal witnesses are checked once per
parent. All extension rows then use the verified Boolean checker. No generated
Lean source relies on Python's validation as a logical premise.
"""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
from nine_catalogue_lean import load_words, lean_array, pack, row_record


def parent_source(order, parent_index, old, raw, targets, checker, target_name=None, all_graphs=False):
    n = order - 1
    target_name = f'table{order}' if target_name is None else target_name
    allow = 'true' if order == 9 else 'false'
    full_index = {mask: i for i, mask in enumerate(targets)}
    checked = [row_record(n, old, m, word, full_index) for m, word in enumerate(raw)]
    terminals = sorted(set(word for word in raw if word % 4 != 2))
    term_index = {word: i for i, word in enumerate(terminals)}
    used = sorted({(word >> 2) % 16384 for word in checked if word % 4 == 2})
    # A terminal-only parent uses a genuine, unused global representative to keep
    # the checker table inhabited. Its checked routes never select this entry.
    if not used:
        used = [0]
    local_index = {j: i for i, j in enumerate(used)}
    local_masks = [targets[j] for j in used]
    rows = []
    for word, proven in zip(raw, checked):
        if word % 4 != 2:
            rows.append(term_index[word] << 2)
        else:
            index = (proven >> 2) % 16384
            rows.append((proven & ~(16383 << 2)) | (local_index[index] << 2))
    name = f'Parent{parent_index}'
    lines = [f'namespace {name}', '',
        f'def values : Array Nat := {lean_array(local_masks)}',
        f'def localTable (i : Fin {len(local_masks)}) : Nat := values[i.val]?.getD 0', '',
        f'def globalIndices : Array Nat := {lean_array(used)}',
        f'def embed (i : Nat) : Fin {len(targets)} :=',
        f'  ⟨(globalIndices[i]?.getD 0)%{len(targets)},Nat.mod_lt _ (by decide)⟩', '',
        f'def routeWords : Array Nat := {lean_array(pack(rows,88))}',
        'def route (m : Nat) : Nat :=',
        f'  (routeWords[m/16]?.getD 0 >>> (88*(m%16))) % {1<<88}', '',
        'set_option maxHeartbeats 0 in', 'set_option maxRecDepth 65536 in',
        f'theorem targetsChecked : every {len(used)} (fun i =>',
        f'    {target_name} (embed i) == values[i]?.getD 0) = true := by rfl', '',
        f'theorem targetEqual (i : Fin {len(used)}) : {target_name} (embed i.val) = localTable i :=',
        '  beq_iff_eq.mp (every_sound targetsChecked i.val i.isLt)', '']
    if all_graphs:
        assert not terminals
    if terminals:
        lines += [f'def terminalWords : Array Nat := {lean_array(terminals)}',
            f'def terminal (i : Fin {len(terminals)}) : Nat := terminalWords[i.val]?.getD 0', '',
            'set_option maxHeartbeats 0 in', 'set_option maxRecDepth 65536 in',
            f'theorem terminalsChecked : every {len(terminals)} (fun i =>',
            f'    terminalCheck {allow} {n} {old} (terminalWords[i]?.getD 0)) = true := by rfl', '',
            f'theorem terminalValid (i : Fin {len(terminals)}) :',
            f'    TerminalValid {allow} {n} {old} (terminal i) :=',
            '  terminalCheck_sound (every_sound terminalsChecked i.val i.isLt)', '',
            'set_option maxHeartbeats 0 in', 'set_option maxRecDepth 65536 in',
            f'theorem rowsChecked : every {1<<n} (fun m =>',
            f'    {"fastUpperRowCheck" if checker == "upper" else "fastRowCheck"} {n} {old} m {len(used)-1} {len(terminals)-1}',
            '      localTable terminal (route m)) = true := by rfl', '',
            f'theorem complete (m : Fin {1<<n}) : ExtensionOutcome {old} m.val := by',
            f'  have rows := {"fastUpperRowCheck_sound" if checker == "upper" else "fastRowCheck_sound"}',
            '    (every_sound rowsChecked m.val m.isLt)',
            '  rcases checked_fast_row terminalValid rows with four | three | ⟨i,representative⟩',
            '  · exact Or.inl four',
            '  · exact Or.inr (Or.inl three)',
            '  · refine Or.inr (Or.inr ⟨embed i.val,?_⟩)',
            '    rw [targetEqual i]',
            '    exact representative']
    else:
        check = 'permutationUpperCheck' if checker == 'upper' else 'permutationCheck'
        lines += ['set_option maxHeartbeats 0 in', 'set_option maxRecDepth 65536 in',
            f'theorem rowsChecked : every {1<<n} (fun m =>',
            f'    {check} {n} {old} m (localTable (rowTarget {len(used)-1} (route m)))',
            '      (rowPermutation (route m)) (rowInverse (route m))) = true := by rfl', '',
            f'theorem complete (m : Fin {1<<n}) : ExtensionOutcome {old} m.val := by',
            f'  have checked := {check}_sound (every_sound rowsChecked m.val m.isLt)',
            '  have represented := checked_permutation checked',
            f'  let i : Fin {len(used)} := rowTarget {len(used)-1} (route m.val)',
            ('  refine ⟨embed i.val,?_⟩' if all_graphs else '  refine Or.inr (Or.inr ⟨embed i.val,?_⟩)'),
            '  rw [targetEqual i]',
            '  exact represented']
    lines += ['',f'end {name}', '']
    return '\n'.join(lines), {'parent_index': parent_index, 'mask': old,
        'transitions': len(raw), 'tags': dict(Counter(word%4 for word in raw)),
        'terminal_witnesses': len(terminals), 'local_targets': len(used),
        'terminal_only_default_target': all(word%4 != 2 for word in raw)}


def generate(packet, output, order, first, parent_count, batch_size, checker):
    if order == 8:
        with gzip.open(packet/'seven-colouring-family.json.gz','rt') as handle:
            seven = json.load(handle)
        parents = [mask for mask, proof in zip(seven['levels'][7],seven['witnesses']) if 'four' not in proof]
    else:
        parents = json.loads((packet/'tables/cores-8.json').read_text())
    targets = json.loads((packet/'tables'/f'cores-{order}.json').read_text())
    records = load_words(packet/'tables'/f'extensions-{order}.u64.gz')
    masks = 1 << (order-1)
    assert len(records) == len(parents)*masks
    assert 0 <= first < len(parents) and 0 < parent_count <= len(parents)-first
    assert batch_size > 0
    output.mkdir(parents=True,exist_ok=True)
    generated = []
    n = order-1
    allow = 'true' if order == 9 else 'false'
    for start in range(first,first+parent_count,batch_size):
        stop = min(start+batch_size,first+parent_count)
        width = stop-start
        name = f'NineCatalogueStage{order}Batch{start}'
        namespace = f'W868.NineCatalogue.Stage{order}Batch{start}'
        lines = ['module','prelude','public import W868Draft.NineCatalogueData',
            'public import W868Draft.'+('NineCatalogueUpper' if checker=='upper' else 'NineCatalogueBoolean'),
            '', 'set_option maxRecDepth 65536', '', '@[expose] public section',f'namespace {namespace}', '',
            'open W868.SevenFamily','',
            'def ExtensionOutcome (old m : Nat) : Prop :=',
            f'  HasFour (extension {n} old m) ∨ ({allow} = true ∧ ThreeColourable (extension {n} old m)) ∨',
            f'    ∃ i, Represents (bits (table{order} i)) (extension {n} old m)', '']
        statistics = []
        for k in range(start,stop):
            body, summary = parent_source(order,k,parents[k],records[k*masks:(k+1)*masks],targets,checker)
            lines.append(body);statistics.append(summary)
        lines += [f'def parentIndex (j : Fin {width}) : Fin {len(parents)} :=',
            f'  ⟨({start}+j.val)%{len(parents)},Nat.mod_lt _ (by decide)⟩','',
            f'theorem complete (j : Fin {width}) (m : Fin {masks}) :',
            f'    ExtensionOutcome (table{n} (parentIndex j)) m.val := by',
            '  rcases j with ⟨j,bound⟩','  match j with']
        for offset,k in enumerate(range(start,stop)):
            lines += [f'  | {offset} =>',
                f'    have source : table{n} (parentIndex (⟨{offset},by decide⟩ : Fin {width})) = {parents[k]} := by decide',
                '    rw [source]',f'    exact Parent{k}.complete m']
        lines += [f'  | j+{width} => omega','',f'end {namespace}','',f'#print axioms {namespace}.complete','']
        path=output/(name+'.lean');path.write_text('\n'.join(lines))
        generated.append({'module':'W868Draft.'+name,'source':str(path.resolve()),
            'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'bytes':path.stat().st_size,
            'first_parent':start,'parent_count':width,'parents':statistics})
    manifest={'order':order,'checker':checker,'first_parent':first,'parent_count':parent_count,
        'global_parent_count':len(parents),'global_target_count':len(targets),
        'input_sha256':{str(path.relative_to(packet)):hashlib.sha256(path.read_bytes()).hexdigest()
            for path in [packet/'tables'/f'cores-{order}.json',packet/'tables'/f'extensions-{order}.u64.gz']},
        'sources':generated}
    path=output/f'stage{order}-{first}-{parent_count}-manifest.json';path.write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({'manifest':str(path),'sources':[{k:v for k,v in row.items() if k!='parents'} for row in generated]},indent=2))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet',type=Path);parser.add_argument('output',type=Path)
    parser.add_argument('--order',type=int,choices=[8,9],required=True)
    parser.add_argument('--first',type=int,default=0)
    parser.add_argument('--parents',type=int,default=16)
    parser.add_argument('--batch-size',type=int,default=32)
    parser.add_argument('--checker',choices=['full','upper'],default='full')
    args=parser.parse_args()
    if not __debug__:raise RuntimeError('assertions must be enabled')
    generate(args.packet,args.output,args.order,args.first,args.parents,args.batch_size,args.checker)


if __name__=='__main__':
    main()
