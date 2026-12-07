"""Emit a stock-kernel Hall proof in small independent closure checks."""
from pathlib import Path
import json
import sys


def emit(data, k, chunk_size=4):
    primes = data['primes']
    n = len(primes)
    states = [[(k, 0)]] + [
        [(int(h,16) & 31, int(h,16) >> 5) for h in layer]
        for layer in data['layers'][k]]
    out = ['prelude','import FastCount','import PhaseTable',
           'namespace PrimeWidth.Replay'+str(k),
           'open PrimeWidth.Hall PrimeWidth.BitSlots PrimeWidth.FastCount',
           'set_option maxRecDepth 20000','set_option maxHeartbeats 0',
           f'private abbrev measure := lowerCount 111 {k}',
           'private abbrev join (x y : Nat) := x ||| y',
           'private theorem chain {target : Nat} {row : List Nat} {rest : List (List Nat)}',
           '    {front next : List (Nat × Nat)} {later : List (List (Nat × Nat))}',
           '    (ok : front.all (checkedCell join measure target rest.length row next) = true)',
           '    (tail : verifyLayers join measure target rest next later=true) :',
           '    verifyLayers join measure target (row::rest) front (next::later) = true :=',
           '  Bool.and_eq_true_iff.mpr ⟨ok,tail⟩','']
    chunks = []
    for i, state in enumerate(states):
        parts=[]
        for j in range(0,len(state),chunk_size):
            name=f'part{i}x{j//chunk_size}'
            parts.append(name)
            literal=', '.join(f'({need}, {bits})' for need,bits in state[j:j+chunk_size])
            out.append(f'private def {name} : List (Nat × Nat) := [{literal}]')
        chunks.append(parts)
        out.append(f'private def front{i} : List (Nat × Nat) := '+(' ++ '.join(parts) if parts else '[]'))
    out += [f'private def rows{n} : List (List Nat) := []',f'private def layers{n} : List (List (Nat × Nat)) := []']
    for i in range(n-1,-1,-1):
        out += [f'private def rows{i} := PhaseTable.row{primes[i]} :: rows{i+1}',
                f'private def layers{i} := front{i+1} :: layers{i+1}']
    out += [f'private theorem suffix{n} : verifyLayers join measure {k} rows{n} front{n} layers{n} = true := by decide +kernel']
    for i in range(n-1,-1,-1):
        p=primes[i]
        pred=f'check{i}'
        out += [f'private def {pred} : Nat × Nat → Bool := checkedCell join measure {k} {n-1-i} PhaseTable.row{p} front{i+1}']
        for part in chunks[i]:
            out.append(f'private theorem ok{part} : {part}.all {pred} = true := by decide +kernel')
        out.append(f'private theorem ok{i} : front{i}.all {pred} = true := by')
        if not chunks[i]:
            out.append('  rfl')
        elif len(chunks[i])==1:
            out.append(f'  exact ok{chunks[i][0]}')
        else:
            out.append(f'  simp only [front{i}, List.all_append, '+', '.join('ok'+part for part in chunks[i])+', Bool.and_true]')
        out += [f'private theorem suffix{i} : verifyLayers join measure {k} rows{i} front{i} layers{i} = true :=',
                f'  chain ok{i} suffix{i+1}']
    out += [f'theorem phase_bound : passes (· ||| ·) (size 111) {k} (PhaseTable.primes.map (allowed 111)) {k} 0=true := by',
            '  rw [PhaseTable.exact_rows]',
            f'  exact passes_mono _ _ _ (lowerCount_le 111 {k}) _ _ _ _',
            f'    (verifyLayers_implies_passes _ _ _ _ _ _ suffix0 ({k},0) (by simp [front0,part0x0]))',
            '#print axioms phase_bound',f'end PrimeWidth.Replay{k}','']
    return '\n'.join(out)


if __name__=='__main__':
    Path(sys.argv[3]).write_text(emit(json.loads(Path(sys.argv[1]).read_bytes()),int(sys.argv[2])))
