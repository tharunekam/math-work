"""Emit independent bounded kernel checks for the exact large integer recurrence.

Each Lean equality checks the complete transition, including every live coefficient.
The final chain joins those equalities in band order. Ordinary compilation of every
generated equality is needed before a full-kernel receipt exists.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

SPEC = importlib.util.spec_from_file_location('calculation', Path(__file__).with_name('reproduce.py'))
calc = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(calc)

CORE = '''import IntegerRecurrence

namespace Fleet687.Rosser.Integer

def blockBands (chunk : Nat) : List Nat :=
  (List.range 4).filterMap fun i =>
    if 4*chunk+i < 509 then some (511-(4*chunk+i)) else none

def advance (stop chunk : Nat) (input : State) : State :=
  (blockBands chunk).foldl (fun st j => band 1229 (2^96) stop j st) input

def staged (stop : Nat) : Nat → State
  | 0 => initial 1229 (2^96)
  | chunk+1 => advance stop chunk (staged stop chunk)

theorem block_order :
    (List.range 128).flatMap blockBands = (List.range 509).map (fun i => 511-i) := by decide +kernel

private theorem staged_as_fold (stop n : Nat) :
    staged stop n = (List.range n).foldl (fun st chunk => advance stop chunk st) (initial 1229 (2^96)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [staged,ih,List.range_succ,List.foldl_append]

private theorem fold_blocks (stop : Nat) (chunks : List Nat) (st : State) :
    chunks.foldl (fun s c => advance stop c s) st =
      (chunks.flatMap blockBands).foldl (fun s j => band 1229 (2^96) stop j s) st := by
  induction chunks generalizing st with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons,List.flatMap_cons,List.foldl_append]
    exact ih _

private theorem fold_offsets (stop : Nat) (xs : List Nat) (st : State) :
    (xs.map (fun i => 511-i)).foldl (fun s j => band 1229 (2^96) stop j s) st =
      xs.foldl (fun s i => band 1229 (2^96) stop (511-i) s) st := by
  induction xs generalizing st with
  | nil => rfl
  | cons i is ih => exact ih _

theorem staged_eq_original (stop : Nat) : staged stop 128 = run 1229 stop 511 3 := by
  rw [staged_as_fold,fold_blocks,block_order,fold_offsets] <;> rfl

end Fleet687.Rosser.Integer

#print axioms Fleet687.Rosser.Integer.block_order
#print axioms Fleet687.Rosser.Integer.staged_eq_original
'''


def encode(state):
    table, inv, err, transitions, cuts = state
    values = ','.join(str(table.get((k//2,k%2),0)) for k in range(2460))
    return f'⟨#[{values}],{inv},{err},{transitions},{cuts},true⟩'


def generate(out, expected):
    out.mkdir(parents=True,exist_ok=True)
    records = []

    def put(name, source, declarations):
        data = source.encode()
        (out/(name+'.lean')).write_bytes(data)
        records.append(dict(name=name,bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),
                            declarations=declarations))

    core_source=Path(__file__).with_name('IntegerRecurrence.lean').read_text(encoding='utf-8')
    put('IntegerRecurrence',core_source,['Fleet687.Rosser.Integer.six_small_bands'])
    put('RosserBlocks',CORE,['Fleet687.Rosser.Integer.block_order','Fleet687.Rosser.Integer.staged_eq_original'])
    for stop in (0,1):
        states = []
        def record(j, table, inv, err, transitions, cuts):
            if (512-j)%4 == 0 or j == 3:
                states.append((dict(table),inv,err,transitions,cuts))
        receipt = calc.compute(stop, observe=record)
        assert receipt == expected[['lower','upper'][stop]] and len(states)==128
        previous = None
        edges = []
        for k,st in enumerate(states):
            name = f'RosserState{stop}_{k:03}'
            outdef = 'out'+str(stop)+'_'+str(k)
            inp = 'initial 1229 (2^96)' if previous is None else 'out'+str(stop)+'_'+str(k-1)
            header = 'RosserBlocks' if previous is None else previous
            theorem = 'block'+str(stop)+'_'+str(k)
            data_source = f'''import RosserBlocks
namespace Fleet687.Rosser.Integer
def {outdef} : State := {encode(st)}
end Fleet687.Rosser.Integer
'''
            put(name,data_source,[])
            edge = f'RosserEdge{stop}_{k:03}'
            edges.append(edge)
            source = f'''import {header}
import {name}
namespace Fleet687.Rosser.Integer
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem {theorem} : advance {stop} {k} ({inp}) = {outdef} := by decide +kernel
end Fleet687.Rosser.Integer
#print axioms Fleet687.Rosser.Integer.{theorem}
'''
            put(edge,source,['Fleet687.Rosser.Integer.'+theorem])
            previous = name
        proof = []
        for k in range(128):
            inp = 'initial 1229 (2^96)' if k==0 else f'out{stop}_{k-1}'
            prev = 'rfl' if k==0 else f'e{k-1}'
            proof.append(f'  have e{k} : staged {stop} {k+1} = out{stop}_{k} := by\n'
                         f'    change advance {stop} {k} (staged {stop} {k}) = _\n'
                         + ('' if k==0 else f'    rw [{prev}]\n') +
                         f'    exact block{stop}_{k}')
        theorem = f'full{stop}_bounded'
        imports = '\n'.join('import '+edge for edge in edges)
        source = f'''{imports}
namespace Fleet687.Rosser.Integer
theorem {theorem} : result 1229 {stop} 511 3 = ({receipt['upper']},true) := by
''' + '\n'.join(proof) + f'\n  unfold result\n  rw [← staged_eq_original {stop},e127] <;> rfl\nend Fleet687.Rosser.Integer\n#print axioms Fleet687.Rosser.Integer.{theorem}\n'
        put('RosserComplete'+str(stop),source,['Fleet687.Rosser.Integer.'+theorem])
    (out/'manifest.json').write_text(json.dumps(records,indent=2)+'\n')
    return records


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory',type=Path)
    options=cli.parse_args()
    expected=json.loads(Path(__file__).with_name('recurrence.json').read_bytes())
    rows=generate(options.directory,expected)
    print(f'{len(rows)} generated sources, {sum(r["bytes"] for r in rows)} total bytes')
