"""Emit exact kernel decision goals for the eight lower wheel intervals."""
from pathlib import Path
import argparse
import json


HERE = Path(__file__).resolve().parent
BLOCK = 65536
CHUNK = 8
START = '''module

public import SizeAwareWheelCover

@[expose] public section
namespace W49.LowerWheelCover

private def blockSize : ℕ := 65536

private def BlockOK (rules : List (ℕ × ℕ)) (start width : ℕ) : Prop :=
  W49.SizeAwareWheelCover.unionMask start width rules % 2^width = 2^width-1

private instance (rules : List (ℕ × ℕ)) (start width : ℕ) : Decidable (BlockOK rules start width) := by
  unfold BlockOK
  infer_instance

private theorem stage_excludes (rules : List (ℕ × ℕ)) (start blocks tail : ℕ)
    (full : ∀ j < blocks, BlockOK rules (start+j*blockSize) blockSize)
    (last : BlockOK rules (start+blocks*blockSize) tail) (short : tail ≤ blockSize)
    {t : ℕ} (lo : start ≤ t) (hi : t < start+blocks*blockSize+tail) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := by
  let j := (t-start)/65536
  let i := (t-start)%65536
  have fit : i < blockSize := by dsimp [i, blockSize]; omega
  have split : start+j*blockSize+i = t := by dsimp [j, i, blockSize]; omega
  by_cases early : j < blocks
  · have out := W49.SizeAwareWheelCover.covered rules (full j early) i fit
    rwa [split] at out
  · have only : j = blocks := by dsimp [j, blockSize] at *; omega
    have small : i < tail := by dsimp [j, i, blockSize] at *; omega
    have out := W49.SizeAwareWheelCover.covered rules last i small
    rw [← only, split] at out
    exact out
'''
OPTIONS = ['set_option maxHeartbeats 0 in', 'set_option maxRecDepth 100000 in']


def stage_lines(index, first, last, primes):
    rules = f'rules{index}'
    blocks, tail = divmod(last-first+1, BLOCK)
    pairs = [f'({p}, {pow(360360, -1, p)})' for p in primes]
    result = ['', f'private def {rules} : List (ℕ × ℕ) := [']
    for pos in range(0, len(pairs), 7):
        result.append('  '+', '.join(pairs[pos:pos+7])+(',' if pos+7 < len(pairs) else ']'))
    for offset in range(0, blocks, CHUNK):
        size = min(CHUNK, blocks-offset)
        prop = f'BlockOK {rules} ({first}+({offset}+i.val)*blockSize) blockSize'
        result += ['', *OPTIONS, f'private theorem group{index}_{offset} (i : Fin {size}) : {prop} :=',
                   f'  (by decide +kernel : ∀ i : Fin {size}, {prop}) i']
    result += ['', *OPTIONS, f'private theorem full{index} (j : ℕ) (bound : j < {blocks}) :',
               f'    BlockOK {rules} ({first}+j*blockSize) blockSize := by']
    for offset in range(0, blocks, CHUNK):
        size = min(CHUNK, blocks-offset)
        result += [f'  by_cases below{offset} : j < {offset+size}',
                   f'  · let i : Fin {size} := ⟨j-{offset}, by omega⟩',
                   f'    have eq : {offset}+i.val = j := by dsimp [i]; omega',
                   f'    simpa only [eq] using group{index}_{offset} i']
    result += ['  omega', '', *OPTIONS, f'private theorem last{index} :',
               f'    BlockOK {rules} ({first}+{blocks}*blockSize) {tail} := by decide +kernel', '',
               f'private theorem stage{index} {{t : ℕ}} (lo : {first} ≤ t) (hi : t ≤ {last}) :',
               '    ¬ W49.FrontierWheelMath.Good (360360*t) := by',
               f'  exact stage_excludes {rules} {first} {blocks} {tail} full{index} last{index}',
               '    (by decide) lo (by dsimp [blockSize]; omega)']
    return result


def emit(stages):
    lines = [START]
    previous = 0
    for idx, (first, last, primes) in enumerate(stages):
        assert first == previous+1 and last >= first and primes
        previous = last
        lines.extend(stage_lines(idx, first, last, primes))
    assert previous == 27750027
    lines += ['', '/-- Every positive wheel multiplier below the 10¹³ endpoint fails the canonical bound. -/',
              'theorem wheel_prefix_exclusion {t : ℕ} (lo : 1 ≤ t) (hi : t ≤ 27750027) :',
              '    ¬ W49.FrontierWheelMath.Good (360360*t) := by']
    for idx, (_, last, _) in enumerate(stages[:-1]):
        lines.extend([f'  by_cases in{idx} : t ≤ {last}', f'  · exact stage{idx} (by omega) in{idx}'])
    lines += [f'  exact stage{len(stages)-1} (by omega) hi', '',
              '#print axioms W49.LowerWheelCover.wheel_prefix_exclusion', '', 'end W49.LowerWheelCover']
    return '\n'.join(lines)+'\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet', type=Path, help='Verified lower-wheel stages.json')
    parser.add_argument('--output', type=Path, default=HERE/'lean/LowerWheelCover.lean')
    args = parser.parse_args()
    payload = json.loads(args.packet.read_text())
    stages = [(s['start_t'], s['end_t'], s['rule_primes']) for s in payload['stages']]
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(emit(stages))
