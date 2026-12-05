"""Store closed certificates in transparent data-valued PLift declarations for sequential elaboration."""
from pathlib import Path
import re,sys

def convert(s):
    # These declarations have concrete closed predicates and exactly one use each.
    chunks=r'(?m)^theorem (pass[0-9]+|g[0-9]+|f[0-9]+) : ([^\n]+?) := by (decide \+kernel|apply combine24 <;> decide \+kernel)$'
    names=[]
    def one(m):
        name,p,t=m.groups();names.append(name);return f'def {name} : PLift ({p}) := ⟨by {t}⟩'
    s=re.sub(chunks,one,s);assert len(names)==110,len(names)
    # Every direct use is outside its introduction and uses the proof field.
    for n in names:s=re.sub(r'(?<!def )\b'+n+r'\b(?!\s*:)',n+'.down',s)
    # Make the 150-path equality and two finite inverse checks data-valued too.
    pattern=r'(?m)^(private )?theorem (paths|allTriples|allPairs) : ([^\n]+) := by decide \+kernel$'
    others=[]
    def another(m):
        pref,n,p=m.groups();others.append(n);return f'{pref or ""}def {n} : PLift ({p}) := ⟨by decide +kernel⟩'
    s=re.sub(pattern,another,s)
    for n in others:s=re.sub(r'(?<!def )\b'+n+r'\b(?!\s*:)',n+'.down',s)
    return s
if __name__=='__main__':
    src,dst=map(Path,sys.argv[1:]);s=convert(src.read_text());dst.write_text(s);print(len(s.encode()))
