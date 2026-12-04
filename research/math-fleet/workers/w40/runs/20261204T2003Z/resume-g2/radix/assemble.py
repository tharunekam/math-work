"""Apply the checked generic propagation lemmas to a persistent map of row masks."""
import argparse
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = HERE.parent / 'packed'

def sources(out):
    text = (P/'PBoard.lean').read_text().split('def modelsClause',1)[1]
    text = 'import Columns\nnamespace W40RadixBoard\ndef modelsClause' + text.replace('W40PackedBoard','W40RadixBoard')
    text = text.replace('hg (neg x) hb.1','col_good hg (neg x) hb.1').replace('hg (i,false) he.1','col_good hg (i,false) he.1').replace('hg (i,true) he.2','col_good hg (i,true) he.2')
    (out/'RadixBoard.lean').write_text(text)
    rows = (P/'PRows.lean').read_text().replace('import PBoard','import RadixBoard').replace('W40PackedBoard','W40RadixBoard')
    rows = rows.replace('t.fill 0 ⟨t.count,0⟩','t.fill 0 .empty')
    s = rows.index('  · intro k hk')
    e = rows.index('  · exact Or.inr',s)
    rows = rows[:s] + '  · trivial\n' + rows[e:]
    (out/'RadixRows.lean').write_text(rows)
    (out/'RadixCheck.lean').write_text((P/'PCheck.lean').read_text().replace('import PRows','import RadixRows').replace('W40PackedBoard','W40RadixBoard'))
    (out/'RadixCase39.lean').write_text((P/'PCase39.lean').read_text().replace('import PCheck','import RadixCheck').replace('W40PackedBoard','W40RadixBoard'))
    (out/'Columns.lean').write_bytes((HERE/'Columns.lean').read_bytes())

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    sources(args.out)
