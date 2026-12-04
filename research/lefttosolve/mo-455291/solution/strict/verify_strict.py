"""Verify the stricter witness, including each temporary self-bounding placement."""
from pathlib import Path
import hashlib,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import verify as basic

def make():
    base,old=basic.make()
    black,white,turn,q=base
    def geometry(row):
        return {(7,6*row+2)},{(7,6*row+3)},{(7,6*row+4)}
    sb,ob,nb=geometry(0);sw,ow,nw=geometry(1)
    black=(black-sb-nb)|ob|sw;white=(white-sw)|sb
    m=list(old)
    m[1]=(m[1]-ob)|nb|sw
    m[2]=(m[2]-nw-sw)|ow
    m[4]=(m[4]-ow)|nw|sb
    m[5]=(m[5]-nb-sb)|ob
    return (black,white,turn,q),m

def check_strict(st,move):
    black,white,turn,q=st;own,enemy=(black,white) if turn else (white,black)
    initial=basic.BOARD-own-enemy;left=initial-move
    original_captures=basic.dead(enemy,left)
    temporary=basic.dead(own|move,left)
    result={}
    for p in sorted(temporary&move):
        essential=original_captures-basic.dead(enemy,left|{p})
        assert essential,(p,'temporarily self-bounding placement contributes to no capture')
        result[str(basic.list_xy({p})[0])]=basic.bit(essential)
    return result

def main():
    start,m=make();b,w,_,_=start
    v={(22,3)};hole={(23,3)}
    sb=b-v;sw=w|hole
    assert len(sb)==len(sw)==228
    key=lambda p:(p[1],p[0])
    prefix=[{v} for pair in zip(sorted(sb,key=key),sorted(sw,key=key)) for v in pair]
    state=(frozenset(),frozenset(),True,1)
    for p in prefix:
        ns,c,win=basic.admissible(state,p)
        assert not c and not win and len(p)==state[3]==1
        state=ns
    entry=[];proof={}
    for name,move in [('opening capture',v),('enter six-turn cycle',m[0])]:
        proof[name]=check_strict(state,move)
        state=basic.explicit(state,move,entry,name)
    old=state;trace=[]
    for j in (1,2,3,4,5,0):
        proof[str(j)]=check_strict(state,m[j])
        state=basic.explicit(state,m[j],trace,j)
    assert old==state
    assert [e['placed'] for e in trace]==[51,206,2,52,206,2]
    assert [e['captured'] for e in trace]==[205,4,51,205,4,50]
    output={'board':[41,12],'indices':'zero based, x + 41*y','opening':[basic.list_xy(p)[0] for p in prefix],
            'entry':entry,'cycle':trace,'prefix_moves':458,'cycle_length':6,
            'repeated_state':{'black_mask':basic.bit(state[0]),'white_mask':basic.bit(state[1]),'black':state[2],'allowance':state[3]},
            'temporarily_self_bounding_placements_and_essential_capture_masks':proof}
    fn=Path(__file__).with_name('certificate.json');fn.write_text(json.dumps(output,indent=2)+'\n')
    print('Strict witness verified: 458 prefix moves and six nonterminal period moves.')
    for t in trace:print(t['phase'],t['allowance'],t['placed'],t['captured'],t.get('legal_by_size','full allowance'),
                        'individually capture-essential self-bounding placements',len(proof[str(t['phase'])]))
    print('sha256',hashlib.sha256(fn.read_bytes()).hexdigest())
if __name__=='__main__':main()
