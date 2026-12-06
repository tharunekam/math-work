"""Test covering witnesses at every residue and prefix and sieve nine million sites."""
from json import dumps
from math import prod


def main():
    primes = (2,3,5,7,11,13,17,19)
    maximum=[]
    for index,p in enumerate(primes):
        period=prod(primes[:index+1])
        flag=bytearray(period+1)
        for q in primes[:index+1]:
            flag[::q]=b"\x01"*(period//q+1)
        prev=1
        best=0
        for n,covered in enumerate(flag[2:],2):
            if not covered:
                best=max(best,n-prev-1)
                prev=n
        best=max(best,period-prev)
        assert best%2==1
        maximum.append(best)
    assert maximum==[1,3,5,9,13,21,25,33]
    pairs=0
    for i in range(len(primes)):
        for j in range(i,len(primes)):
            assert maximum[i]+2*(j-i)<=maximum[j]
            if i: assert maximum[i]+6*((j-i)//2)+2*((j-i)%2)<=maximum[j]
            pairs+=1
    covers,spots,pairs_of_primes=0,0,0
    for i in range(4):
        ps=primes[:i+1]
        q,r=primes[i+1:i+3]
        for residue in range(prod(ps)):
            length=0
            while any((length+1-residue)%p==0 for p in ps):
                length+=1
            for y in range(length+1):
                covers+=1
                delta=(residue%2==0)
                extra=y+1 if (y+1)%2==0 else y+2
                for n in range(1,y+3):
                    assert any((n-residue-delta)%p==0 for p in ps) or (n-extra)%q==0
                    spots+=1
                if i:
                    holes=[n for n in range(y+1,y+7) if (n-residue)%2 and (n-residue)%3]
                    assert len(holes)==2
                    assert all(any((n-residue)%p==0 for p in ps) or
                               (n-holes[0])%q==0 or (n-holes[1])%r==0 for n in range(1,y+7))
                    pairs_of_primes+=1
    for t in range(6):
        for b in range(2):
            for c in range(3):
                holes=[i for i in range(1,7) if (t+i)%2!=b and (t+i)%3!=c]
                assert len(holes)==2
                for i in range(1,7):
                    assert (t+i)%2==b or (t+i)%3==c or i in holes
    assert (pairs,covers,spots,pairs_of_primes)==(36,768,2804,765)
    print(dumps({"maxima":maximum,"ordered_pairs":pairs,"assignment_prefixes":covers,
                 "one_prime_position_checks":spots,"two_prime_extensions":pairs_of_primes}))


if __name__=="__main__":
    main()
