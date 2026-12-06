"""Encode the negation of the registered P110 H4 as two-colouring clauses on positions 0 through 217."""
from pathlib import Path
import argparse,hashlib,json

RED=(108,110)
BLUE=(97,103,109,217)
PARENT='1be1db069576aac9bbe0311415f2637c0dafa47b'

def clauses():
    for position in RED:
        yield (position+1,)
    for position in BLUE:
        yield (-(position+1),)
    for length,sign in [(3,-1),(15,1)]:
        for step in range(1,218):
            for start in range(218-(length-1)*step):
                yield tuple(sign*(start+offset*step+1) for offset in range(length))

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('parent',type=Path);p.add_argument('cnf',type=Path);args=p.parse_args();src=args.parent.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(src)).encode()+b'\0'+src).hexdigest()==PARENT
    rows=list(clauses());assert len(rows)==13368
    with args.cnf.open('w') as out:
        print('p cnf',218,len(rows),file=out)
        for row in rows:print(*row,0,file=out)
    print(json.dumps({'parent_git':PARENT,'vars':218,'clauses':len(rows),'fixed':len(RED)+len(BLUE),'red_triples':sum(len(c)==3 for c in rows),'blue_15tuples':sum(len(c)==15 for c in rows),'sha256':hashlib.sha256(args.cnf.read_bytes()).hexdigest()}))

if __name__=='__main__':main()
