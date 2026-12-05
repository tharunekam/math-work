"""Build the conditional root with both exact, closed computational obligations exposed."""
import argparse
from pathlib import Path
from assemble import NS,STEM
p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--modular',action='store_true');a=p.parse_args()
text=a.source.read_text()
i=text.index('def rowCovered');j=text.index('theorem cover (passes : Passed)',i)
text=text[:i]+text[j:]
text=text.replace('theorem cover (passes : Passed) (h : Coloring)', 'def Covered : Prop := (nodes.all fun n => nodes.all (ruled n)) = true\n\ntheorem cover (passes : Passed) (all_ruled : Covered) (h : Coloring)')
text=text.replace(' (passes : W40FullPairs.Passed) : ', ' (passes : W40FullPairs.Passed) (covered : W40FullCover.Covered) : ').replace(':= W40FullCover.cover passes\n',':= W40FullCover.cover passes covered\n')
if a.modular:
    i=text.index('namespace W40FullCover');k=text.index('def Covered',i)
    text='import CoverBase\nnamespace W40FullCover\nopen W40Coloring W40Reflection W40PairData W40FullPairs\n'+text[k:]
a.out.write_text(text)
