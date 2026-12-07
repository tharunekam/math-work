"""Filter the independent full-scale masks using the sole exceptional order."""
from array import array
from hashlib import sha256
from pathlib import Path
import json

def refine():
    words=Path(__file__).with_name('gap-parts-65535.hex').read_text().splitlines()
    width=22; modulus=1<<width; mask=modulus-1
    odd_prefix=array('I',[1])*modulus
    for a in range(1,modulus):
        odd_prefix[a]=(odd_prefix[a-1]*(a if a%2 else 1))&mask
    def factorial_limit(u):
        out=1; n=(u<<width)-1
        while n:
            out=out*odd_prefix[n&mask]&mask
            n//=2
        return out
    def passes(q,d,A):
        # Integer comparisons avoid all floating logarithms.
        num=pow(271828*q*(q-1),32); den=pow(800000*d,32)
        return d*((num//den).bit_length()-1)<32*(q+A+1)
    refined=[]; retained=0; failed_mod32=0; failed_mass=0; near=0
    for index,word in enumerate(words):
        u=2*index+1; incoming=int(word,16); result=0
        diff=factorial_limit(u)-1
        assert diff
        b=(diff&-diff).bit_length()
        for s in range(1,incoming.bit_length()):
            if not (incoming>>s)&1: continue
            if s>=2 and s>=b-1:
                if b<=5:
                    failed_mod32+=1;continue
                g=u<<s;A=(g-1).bit_length()-1+b-1;K=1<<A
                if not (passes(K-1,g-2,A) or passes(K-3,g+2,A)):
                    failed_mass+=1;continue
                near+=1
            result|=1<<s
        refined.append(format(result,'x'));retained+=result.bit_count()
    digest=sha256(('\n'.join(refined)+'\n').encode()).hexdigest()
    return dict(pairs=retained,near=near,mod32=failed_mod32,mass=failed_mass,maskSHA256=digest)

if __name__=='__main__':print(json.dumps(refine()))
