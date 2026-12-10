"""Pack a diagnostic Hall transcript for independent Lean verification.

A boundary records exact packed adjacency and exclusion matrices. An internal
reference occupies one preorder token in its parent; every boundary is entered
at exactly the positive or negative state recorded by the parent transition.
"""
import argparse
from array import array
import json
from pathlib import Path
import sys
from dead_transcript import State, tail_lists, trees, lean_list
from sym_render import checked_orbit

MODEL_BASE = 45056
REFERENCE_BASE = 49152

def is_split(token):
    return 70 <= token < 11095

def is_negative_leaf(token):
    return token < 70 or 28500 <= token < 28570 or 30000 <= token < 34480



def pack_rows(rows):
    return sum(w<<(35*i) for i,w in enumerate(rows))


def packed_perm(p):
    return sum(v<<(6*i) for i,v in enumerate(p))


def pack(mask,tokens,model_file,classifier,cut,max_words):
    data=array('H')
    with tokens.open('rb') as f:
        data.frombytes(f.read())
    if sys.byteorder!='little':
        data.byteswap()
    if any(not (is_negative_leaf(t) or is_split(t) or t == 65535) for t in data):
        raise ValueError("unsupported raw opcode; Hall packets use exact disjoint ranges")
    # Compute subtrees right-to-left. Keep the local representation maximal,
    # promoting larger children to subordinate shards when a block would overflow.
    cuts=set()
    if max_words:
        children=[]
        for i in range(len(data)-1,-1,-1):
            if is_split(data[i]):
                left=children.pop()
                right=children.pop()
                children_here=[left,right]
                n=1+left[1]+right[1]
                for child,size in sorted(children_here,key=lambda item:-item[1]):
                    if n<=max_words: break
                    cuts.add(child);n-=size-1
                children.append((i,n))
            else:
                children.append((i,1))
        if len(children)!=1 or children[0][0]!=0:
            raise ValueError('incomplete preorder tree')
    max_height=0
    pos=0
    mi=0
    chunks=[]
    wit=[json.loads(line) for line in model_file.read_text().splitlines()] if model_file else []
    def entry(state):
        return [hex(pack_rows(x)) for x in (*state.a,*state.f)]
    def shard(state):
        nonlocal pos,mi
        start=pos
        seed=entry(state)
        refs=[]
        local=[]
        def visit(s,d):
            nonlocal pos,mi,max_height
            max_height=max(d+1,max_height)
            token=data[pos]
            if (d and pos in cuts) if max_words else (d==cut and is_split(token)):
                child=shard(s)
                if len(refs) >= 16384:
                    raise ValueError("too many shared references for u16 encoding")
                local.append(REFERENCE_BASE+len(refs));refs.append(child)
                return
            pos+=1
            if token==65535:
                if mi>=len(wit):
                    raise ValueError('missing positive witness')
                if mi >= REFERENCE_BASE - MODEL_BASE:
                    raise ValueError("too many model witnesses for Hall packet encoding")
                local.append(MODEL_BASE+mi);mi+=1
                return
            local.append(token)
            if is_negative_leaf(token):
                return
            code,l=divmod(token-70,35)
            sym,p=divmod(code,35)
            yes,_=s.branches(p,l)
            orbit=checked_orbit(s,p,l,sym)
            fs=(s.f[0].copy(),s.f[1].copy())
            for pp,ll in orbit:
                fs[0][pp]|=1<<ll;fs[1][ll]|=1<<pp
            visit(yes,d+1);visit(State(s.a,fs),d+1)
        visit(state,0)
        enc=sum(t<<(16*i) for i,t in enumerate(local))
        idx=len(chunks)
        chunks.append({'id':idx,'preorder':[start,pos],'words':len(local),'seed':seed,
                       'packed':hex(enc),'refs':refs})
        return idx
    rt=shard(State.of(trees(classifier),mask))
    if pos!=len(data) or mi!=len(wit):
        raise ValueError('unused trace or witnesses')
    return {'mask':mask,'root':rt,'height_limit':max_height,'tokens':len(data),
            'witnesses':wit,'chunks':chunks}


def lean_document(pkg):
    m=pkg['mask'];tag=f'hallPacket{m}';chunks=pkg['chunks']
    lines=['import ClassifierHallPacked','import PackedCert','','namespace Cage70.Checker','','set_option maxRecDepth 100000',
           'set_option maxHeartbeats 0','']
    ws=pkg['witnesses']
    if ws:
        lines.append(f'def {tag}Witness : Nat → ModelWitness')
        for i,w in enumerate(ws):
            p,l=w['p'],w['l']
            packed=[packed_perm(a) for a in [p,[p.index(x) for x in range(35)],l,[l.index(x) for x in range(35)]]]
            vals=' '.join(hex(x) for x in packed)
            lines.append(f'  | {i} => indexedWitness {w["t"]} {str(w["flip"]).lower()} {vals}')
        lines.append('  | _ => defaultWitness')
    else:
        lines.append(f'def {tag}Witness (_ : Nat) : ModelWitness := defaultWitness')
    for c in chunks:
        n=c['id']
        if c['refs']:
            lines.append(f'def {tag}Ref{n} : Nat → HallCert')
            for j,k in enumerate(c['refs']):
                lines.append(f'  | {j} => {tag}C{k}')
            lines.append('  | _ => .deadPoint 0')
            ref=f'{tag}Ref{n}'
        else:
            ref='noHallRef'
        lines.append(f'def {tag}C{n} : HallCert := (decodeHallCert {tag}Witness {ref} {pkg["height_limit"]} {c["packed"]}).1')
    b,c='CageWitness.Examples.b','CageWitness.Examples.c'
    bind=''
    yes,no=tail_lists(m)
    lines+=[f'def {tag}Edges : List (ℕ × ℕ) := '+lean_list(yes),
            f'def {tag}Absent : List (ℕ × ℕ) := '+lean_list(no),
            f'theorem {tag}_checked{bind} :',
            f'    checkFromHall {b} {c} {tag}C{pkg["root"]} {tag}Edges {tag}Absent = true := by',
            '  decide +kernel','','end Cage70.Checker','']
    return '\n'.join(lines)


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('mask',type=int)
    cli.add_argument('tokens',type=Path)
    cli.add_argument('--witness',type=Path)
    cli.add_argument('--cut',type=int,default=6)
    cli.add_argument('--max-words',type=int,default=511)
    cli.add_argument('--classifier',type=Path,required=True)
    cli.add_argument('--json',type=Path)
    cli.add_argument('--lean',type=Path)
    a=cli.parse_args()
    if not 1<=a.cut<=12:
        raise ValueError('bad shard height')
    pkg=pack(a.mask,a.tokens,a.witness,a.classifier,a.cut,a.max_words)
    if a.json:a.json.write_text(json.dumps(pkg,separators=(',',':'))+'\n')
    if a.lean:a.lean.write_text(lean_document(pkg))
    print(json.dumps({'mask':a.mask,'tokens':pkg['tokens'],'shards':len(pkg['chunks']),
                      'longest_shard':max(r['words'] for r in pkg['chunks']),
                      'witnesses':len(pkg['witnesses'])}))

if __name__=='__main__':
    main()
