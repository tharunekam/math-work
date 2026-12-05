"""Emit the Lean mask constants for the nine-cell mixed-clock certificate."""
from asymmetric_thresholds import build_layers, next_sets


def generate():
    words, _, phases = build_layers((8, 9), next_sets())
    assert len(phases) == 5
    print('private def masks : ℕ → Bool → List Nat')
    for i, rows in enumerate(phases):
        for n, cells in enumerate(rows):
            state = str(i) if i < 4 else '_'
            motif = ['false', 'true'][n]
            values = ', '.join(hex(sum(1 << j for j in S)) for S in cells)
            print(f'  | {state}, {motif} => [{values}]')
    print('\nprivate def outputs : Bool → Nat')
    for n, cells in enumerate(phases[-1]):
        bits = [{int(w) | (s & 1) for s in S} for w, S in zip(words[n], cells)]
        assert all(len(v) == 1 for v in bits)
        value = sum(next(iter(v)) << i for i, v in enumerate(bits))
        print(f"  | {['false','true'][n]} => {hex(value)}")


if __name__ == "__main__":
    generate()
