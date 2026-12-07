"""Replay the full length classification using only Python's integer arithmetic."""
import argparse,csv,gzip,io,json
from pathlib import Path
from math import gcd
from verify_composites import encoded_factorization


def rows(path):
    data=gzip.decompress(path.read_bytes()) if path.suffix=='.gz' else path.read_bytes()
    return csv.reader(io.StringIO(data.decode()))


def exact_order(m,o):
    assert o>=1 and pow(10,o,m)==1
    ps=encoded_factorization(o)[::2] if o>1 else []
    assert all(pow(10,o//p,m)!=1 for p in ps)


def main():
    ap=argparse.ArgumentParser();ap.add_argument("prefixes",type=Path);ap.add_argument("positives",type=Path);ap.add_argument("negatives",type=Path);a=ap.parse_args()
    prefixes={}
    data=gzip.decompress(a.prefixes.read_bytes()).decode() if a.prefixes.suffix==".gz" else a.prefixes.read_text()
    for ln in data.splitlines():
        f,c,last=map(int,ln.split());assert f not in prefixes
        fac=encoded_factorization(f)
        assert c==int("".join(map(str,fac))) and last==fac[-2]
        assert 10*c<f-10<=100*c and gcd(10*c,f-10)==1
        prefixes[f]=(c,last)
    done=set()
    positives=negative_orders=incompatible=0
    it=rows(a.positives);assert next(it)==['F','C','first_length','period']
    for line in it:
        f,c,first,o=map(int,line);d=f-10
        assert f not in done and prefixes[f][0]==c and first>0
        exact_order(d,o)
        assert (10*c*pow(10,first,d)+1)%d==0
        assert first<=o or (first-o<=len(str(prefixes[f][1]))+1 and (10*c*10**(first-o)+1)//d<=prefixes[f][1])
        done.add(f);positives+=1
    for line in rows(a.negatives):
        f=int(line[0]);assert f not in done
        c,last=prefixes[f];d=f-10
        u=(-pow(10*c,-1,d))%d
        if line[1]=='subgroup':
            m,o=map(int,line[2:]);assert m>1 and d%m==0 and o>=1
            assert pow(10,o,m)==1 and pow(u,o,m)!=1
            negative_orders+=1
        else:
            assert line[1]=='incompatible'
            m,o,i,n,t,j=map(int,line[2:]);assert m>1 and n>1 and d%m==d%n==0
            exact_order(m,o);exact_order(n,t)
            assert pow(10,i,m)==u%m and pow(10,j,n)==u%n and (i-j)%gcd(o,t)!=0
            incompatible+=1
        done.add(f)
    assert done==set(prefixes)
    print(json.dumps({"input_prefixes":len(prefixes),"complete_positive_progressions":positives,"subgroup_obstructions":negative_orders,
                      "incompatible_local_exponents":incompatible,"accounted_for":len(done)},sort_keys=True))


if __name__=="__main__":
    main()
