"""Verify a finite graph certificate with explicit postorder references to earlier boards."""
from pathlib import Path
import hashlib,json,sys,time
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'sixteen-at-leaves'))
from replay import Replay

def unpack(data):
    it=iter(data)
    def varint():
        n=0
        offset=0
        while True:
            b=next(it)
            n+=(b&127)<<offset
            if b<128:return n
            assert offset<128
            offset+=7
    count=varint()
    aliases={}
    current=0
    for _ in range(count):
        current+=varint()
        previous=current-varint()
        size=varint()
        rank=varint()
        digits=[]
        for base in range(1,size-1):
            rank,digit=divmod(rank,base)
            digits.append(digit)
        assert rank==0
        unused=list(range(2,size))
        perm=[0,1]
        for digit in reversed(digits):
            perm.append(unused.pop(digit))
        assert not unused and current not in aliases and 0<=previous<current
        aliases[current]=(previous,perm)
    assert next(it,None) is None
    return aliases

class MemoReplay(Replay):
    def __init__(self,raw,packed,terminals,aliases,mode):
        super().__init__(None,False,raw,packed,terminals,(3,7) if mode==6 else (3,7,15))
        self.aliases=aliases
        self.wanted={index for index,_ in aliases.values()}
        self.established={}
        self.checked_pairs=0
    def node(self,graph):
        start=self.cursor
        if start not in self.aliases:
            super().node(graph)
        else:
            assert start<len(self.tape) and self.tape[start]==25
            self.cursor+=1
            self.stats['nodes']+=1
            previous,image=self.aliases[start]
            assert previous in self.established, "a referenced inference has not yet completed"
            old=self.established[previous]
            n=len(old)
            assert len(graph)==n and len(image)==n and image[:2]==[0,1] and sorted(image)==list(range(n))
            for i in range(n):
                for j in range(n):
                    assert (old[i]>>j)&1 == (graph[image[i]]>>image[j])&1, (start,previous,i,j)
            self.checked_pairs+=n*n
        if start in self.wanted:
            self.established[start]=graph.copy()
    def verify(self):
        result=self.run()
        assert self.established.keys()==self.wanted
        assert sum(v==25 for v in self.tape)==len(self.aliases)
        return dict(result,copies=len(self.aliases),cached=len(self.established),checked_adjacencies=self.checked_pairs)

def verify(directory,mode):
    def get(suffix):
        return (directory/f'case{mode}.{suffix}').read_bytes()
    raw,packed,per,term=(get(k) for k in ['raw','bin','per','json'])
    started=time.monotonic()
    state=MemoReplay(raw,packed,json.loads(term),unpack(per),mode)
    result=state.verify()
    result['seconds']=round(time.monotonic()-started,3)
    result['mode']=mode
    result['metadata_sha256']=hashlib.sha256(per).hexdigest()
    result['metadata_bytes']=len(per)
    (directory/f'physical-{mode}.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)

if __name__=='__main__':
    verify(Path(sys.argv[1]),int(sys.argv[2]))
