"""Compact row proof terms by sharing the finite case split across all rows."""
from pathlib import Path
import argparse,json
p=Path(__file__).parent
cli=argparse.ArgumentParser();cli.add_argument('--keep',type=Path);args=cli.parse_args()
saved=set(json.loads(args.keep.read_text())) if args.keep else set()
for ph in range(2):
 for i in range(300):
  module=f'PureP{ph}Row{i:03}'
  if module in saved:continue
  path=p/(module+'.lean');s=path.read_text()
  if 'import PureFinCases' in s:continue
  beg=s.index('  intro b\n');end=s.index('#print axioms')
  arg=f'  exact cases30 (P := fun b => labelChunk tree {ph} {i} b = true)\n    '+' '.join(f'checked_{i}_{k}' for k in range(30))+'\n'
  path.write_text(s[:beg].replace('import PureGridSlices','import PureFinCases')+arg+s[end:])
