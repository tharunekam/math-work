"""Replace external RUP hints in the W93 integer encoding with computed ones."""
import argparse
from pathlib import Path
import re
from recover import clause_table

def generate(source, cert, lean, output, geometry=None):
    _, rows = clause_table(source, cert, geometry)
    count = len(rows)
    literals = 2 + max(v for c in rows for v in c)
    bits = max(map(len, rows)).bit_length()
    text = lean.read_text()
    start = text.index('def reason0 : Array Nat')
    end = text.index('def rowOK (i : Nat)',start)
    literal_part = text[:start]
    assert 'def litList ' in literal_part
    inserted = Path(__file__).with_name('Recovery.lean.in').read_text()
    for pattern, value in [('NUM_ROWS',count),('NUM_LITERALS',literals),('NUM_PLANES',bits)]:
        inserted = inserted.replace(pattern,str(value))
    text = literal_part + 'def db (i : Nat) := litList i\n\n' + inserted + '\n' + text[end:]
    if "/-!" not in text.split("namespace W93Sem",1)[0]:
        text = text.replace("namespace W93Sem", "/-! Finite signotope certificate with deterministic unit propagation. -/\n\nnamespace W93Sem", 1)
    output.write_text(text)
    print(f'{output}: {len(text.encode())} bytes; {count} rows, {literals} literal slots, {bits} count bits')

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    for n in ['source','certificate','lean','output']: parser.add_argument(n,type=Path)
    parser.add_argument("--geometry",type=Path)
    args=parser.parse_args()
    generate(args.source,args.certificate,args.lean,args.output,args.geometry)
