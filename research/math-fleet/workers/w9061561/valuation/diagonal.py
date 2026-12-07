"""Check distinct input and output counts independently of the weighted tables."""
from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent

def raw(w):return ''.join(str(abs(int(i)-int(j)))for i,j in zip(w,w[1:]))

def direct(h):
    ys=set();count=0;mod=5**(h+2)
    for i in range(10**h):
        ds=(str(i).zfill(h) if h else '')+'003'; y=raw(ds)
        if (8*int(y)+1)%mod==0:
            count+=1;ys.add(y)
    return count,ys

def pred(mask,e):return ((mask<<e)|(mask>>e))&1023

def recurrence(maxh):
    inputs={(0,'03'):1}; outputs={'03':1}; counts=[]
    for h in range(maxh+1):
        assert set(outputs)==set(y for _,y in inputs);counts.append((sum(inputs.values()),set(outputs)))
        new={};so={};mod=5**(h+3)
        for (a,y),multiplicity in inputs.items():
            for b in range(10):
                z=str(abs(a-b))+y
                if (8*int(z)+1)%mod==0:new[(b,z)]=new.get((b,z),0)+multiplicity
        for y,S in outputs.items():
            for e in range(10):
                z=str(e)+y;t=pred(S,e)
                if t and (8*int(z)+1)%mod==0:so[z]=t
        inputs,outputs=new,so
    return counts

def main():
    vals=recurrence(15);rows=[]
    for h,(n,ys) in enumerate(vals):
        if h<=6:assert direct(h)==(n,ys)
        rows.append({'additional_digits':h,'input_words':n,'distinct_output_words':len(ys),'output_set_sha256':hashlib.sha256(('\n'.join(sorted(ys))+'\n').encode()).hexdigest(),'complete_literal_input_enumeration':h<=6})
    (D/'diagonal-receipt.json').write_text(json.dumps(rows,indent=2)+'\n');print([(d['additional_digits'],d['input_words'],d['distinct_output_words']) for d in rows])
if __name__=='__main__':main()
