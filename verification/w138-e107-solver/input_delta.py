from pathlib import Path
import sys
from pools import info
from assemble import numeral_table
from pack_seed19 import pack
def zigzag(a,b):
    return 2*(a-b) if a>=b else 2*(b-a)-1
def code(ds):
    _,w=min((sum(1+b+(d>>b) for d in ds),b) for b in range(12))
    x=1
    for d in reversed(ds):x=(((x<<w)+d%(1<<w))*2+1)<<(d>>w)
    return 16*x+w
def fit(path):
    b,rows,h=info(path);rows=rows[:len(b)];nw=max(v for c in rows for v in c).bit_length()
    for g in [2,4,8,16]:
        direct=[];diff=[]
        for i,row in enumerate(rows):
            if i%g==0:direct.append(pack(row,nw));continue
            prev=rows[i-1];ds=[zigzag(x,prev[k] if k<len(prev) else 0) for k,x in enumerate(row)];diff.append(code(ds))
        print(g,len(numeral_table("lA",direct,128))+len(numeral_table("lD",diff,128)),flush=True)
if __name__=='__main__':fit(Path(sys.argv[1]))
