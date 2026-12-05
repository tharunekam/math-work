"""Read emitted Rice and two-level Huffman lookup tables independently."""
from pathlib import Path
import importlib.util
import os
import re

def reference():
    path = Path(os.environ.get("W140_REFERENCE_VALIDATOR", str(Path(__file__).resolve().parents[2] / "pure-resolution" / "reproduce" / "validate.py")))
    s = importlib.util.spec_from_file_location("w140_original_parent_validator", path)
    module = importlib.util.module_from_spec(s)
    s.loader.exec_module(module)
    return module

def accessor(source, name):
    words = re.search(r'^def '+name+r' : Array Nat := #\[([^\n]+)\]$',source,re.M)
    args = re.search(name+r'\.getD \(i / (\d+)\) 0 >>> \((\d+) \* \(i % (\d+)\)\)\) % (\d+)',source)
    if not words or not args: raise ValueError('packed page declaration differs')
    span,bits,page,limit=map(int,args.groups())
    if span!=page or limit!=1<<bits:raise ValueError('invalid packed page geometry')
    items=[int(x,0) for x in words[1].split(',')]
    return lambda offset: items[offset//span] >> (bits * (offset%span)) & (limit-1)

def digit_reader(src):
    first=accessor(src,'prefixFirst')
    tail=accessor(src,'prefixTail')
    width=int(re.search(r'\(\(x >>> (\d+)\) % \(1 <<< \(info % 8 \+ 1\)\)\)',src)[1])
    modulus=int(re.search(r'let first := prefixFirstAt \(x % (\d+)\)',src)[1])
    if modulus!=1<<width:raise ValueError('two-level prefix mismatch')
    def read(word):
        v=first(word%modulus)
        reads=1
        if v%16==0:
            meta=v//16
            v=tail(meta//8+(word//modulus)%(1<<((meta%8)+1)))
            reads+=1
        if not v%16:raise ValueError('zero-width digit')
        return v//16,word>>(v%16),reads
    return read

def decode(source):
    src=source.read_text()
    original=reference()
    unions=original.numerical_pages(src,'setUnions')
    words=original.numerical_pages(src,'memberships')
    read=digit_reader(src)
    group=int(re.search(r'let g := i / (\d+)',src)[1])
    base=int(re.search(r'if j < (\d+) then \[\] else',src)[1])
    if len(words)!=len(unions):raise ValueError('array length mismatch')
    decoded=[]
    lookups=0;digits=0
    for ids,word in zip(unions,words):
        sets=[[] for _ in range(group)]
        prev=0
        for j in original.union(ids):
            symbol,word,reads=read(word)
            zeros=(prev&-prev).bit_length()-1 if prev else 0
            mask=((symbol<<zeros)|(symbol>>(group-zeros)))% (1<<group)
            if not mask:raise ValueError('decoded group with no memberships')
            for k in range(group):
                if mask>>k&1:sets[k].append(j)
            prev=mask;lookups+=reads;digits+=1
        if word!=1:raise ValueError('incomplete stream')
        decoded.extend(sets)
    return base, decoded

def exhaustive(source, reference_source):
    src=source.read_text();ref=reference_source.read_text()
    book=int(re.search(r'^def maskBook : Nat := (\S+)$',ref,re.M)[1],0)
    read=digit_reader(src)
    orig=reference()
    dynamic=int(re.search(r'let \(m,y\) := membershipDigit (\d+) 0 x',ref)[1])-1
    for word in range(1<<dynamic):
        extended=word+(0xa5a5<<dynamic)
        if read(extended)[:2]!=orig.digit(book,extended):
            raise ValueError(f'prefix mismatch at {word}')
    return 1<<dynamic
