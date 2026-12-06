"""Check all delimiter pairs in generated Lean outside strings and nested comments."""
from pathlib import Path
import sys

def check(path):
    source=path.read_text()
    pairs={'(':')','[':']','{':'}','#[':']'}
    start=[];line=1;comment=0;string=False;escape=False;i=0
    while i<len(source):
        ch=source[i]
        two=source[i:i+2]
        if ch=='\n':line+=1
        if comment:
            if two=='/-':comment+=1;i+=2;continue
            if two=='-/':comment-=1;i+=2;continue
        elif string:
            if escape:escape=False
            elif ch=='\\':escape=True
            elif ch=='"':string=False
        elif two=='/-':comment=1;i+=2;continue
        elif two=='--':
            end=source.find('\n',i);i=len(source) if end<0 else end;continue
        elif ch=='"':string=True
        elif ch in '([{':start.append((ch,line))
        elif ch in ')]}':
            if not start or pairs[start[-1][0]]!=ch:raise ValueError(f'{path}:{line} {ch} at {start[-6:]}')
            start.pop()
        i+=1
    if start or comment or string:raise ValueError(f'{path}: unterminated {start}, comment={comment}, string={string}')
    print(path.name, 'balanced')
if __name__=='__main__':
    for path in map(Path, sys.argv[1:]):check(path)
