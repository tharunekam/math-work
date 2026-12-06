"""Keep only authenticated packet leaves read by a single registered subtree."""
import re

def sparse_packet(source, first, last):
    m=re.search(r'(private def packet : Packet :=\n\s*⟨)(.*?)(,\s*\d+,\s*⟨\[)',source,re.S)
    tokens=re.findall(r'\([BW]|0x[\da-f]+|0|\)|,',m[2])
    position=0
    def prune(index,stride,low,high):
        nonlocal position
        kind=tokens[position];position+=1
        if kind=='(W':
            number=tokens[position];position+=1
            node=f'(W {number})' if index*512<=high+2 and low<=(index+1)*512 else '(W 0)'
        else:
            assert kind=='(B'
            left=prune(index,stride*2,low,high)
            right=prune(index+stride,stride*2,low,high)
            node='(W 0)' if left==right=='(W 0)' else f'(B {left} {right})'
        assert tokens[position]==')';position+=1
        return node
    bits=prune(0,1,first[0]//8,(last[0]+7)//8)
    assert tokens[position]==',';position+=1
    sparse=prune(0,1,first[1],last[1])
    assert position==len(tokens)
    return source[:m.start(2)]+bits+',\n   '+sparse+source[m.end(2):]
