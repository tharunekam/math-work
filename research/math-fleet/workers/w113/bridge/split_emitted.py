"""Distribute a generated affine-region proof across independent Lean modules.

No theorem body is edited. Root contexts are declared once. Leaf modules import
that context and are mutually independent. The final module imports all leaf
modules, then proves the finite tree combination exactly as in the input.
"""
import argparse
import base64
from collections import Counter
import hashlib
import io
import json
import lzma
from pathlib import Path
import re
import tarfile


def sha(x):
    return hashlib.sha256(x).hexdigest()


def split(source, destination, prefix, entry, leaves_per_file, bytes_per_file):
    buf=source.read_text()
    heads=list(re.finditer(r'^namespace (W113Vega13\.C\d+(?:Subtree\d+)?)(?:\.N(\d+))?\n',buf,re.M))
    if len(heads)<3 or heads[0].group(2) or heads[-1].group(2):
        raise ValueError('expected root, affine or contradiction leaves, and the join namespace')
    namespace=heads[0].group(1)
    assert all(h.group(1)==namespace and (h.group(2) is not None) for h in heads[1:-1])
    assert len({h.group(2) for h in heads[1:-1]})==len(heads)-2
    prologue=buf[:heads[0].start()]
    root=buf[heads[0].start():heads[1].start()]
    leaf_blocks=[buf[a.start():b.start()] for a,b in zip(heads[1:-1],heads[2:])]
    join=buf[heads[-1].start():]
    assert root+''.join(leaf_blocks)+join==buf[len(prologue):]
    assert all(re.search(r'theorem conclusion : AffineWireTree.Solves t\d+ goal',b) for b in leaf_blocks)
    names=[h.group(2) for h in heads[1:-1]]
    assert Counter(names)==Counter(re.findall(r':= N(\d+)\.conclusion$',join,re.M))
    assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',prefix) and re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',entry)
    inc=prefix+'Contexts'
    options='\n'.join(l for l in prologue.splitlines() if l.startswith('set_option '))+'\n\n'
    out={inc+'.lean':(prologue+root).encode()}
    children={int(a):(int(b),int(c)) for a,b,c in re.findall(
        r'^theorem solve(\d+) : .* := AffineWireTree\.combine .*? goal solve(\d+) solve(\d+)$',join,re.M)}
    by_id={int(name):i for i,name in enumerate(names)}
    all_ids=set(by_id)|set(children)
    roots=all_ids-{child for pair in children.values() for child in pair}
    assert len(roots)==1 and len(all_ids)==2*len(by_id)-1
    descendants={};sizes={}
    def measure(n):
        if n in by_id:
            ix=by_id[n];descendants[n]=[ix];sizes[n]=len(leaf_blocks[ix].encode());return
        l,r=children[n];measure(l);measure(r)
        descendants[n]=descendants[l]+descendants[r];sizes[n]=sizes[l]+sizes[r]
    tree_root=next(iter(roots));measure(tree_root)
    assert descendants[tree_root]==list(range(len(leaf_blocks)))
    groups=[]
    def partition(n):
        if n in by_id or (len(descendants[n])<=leaves_per_file and sizes[n]<=bytes_per_file):
            groups.append((n,descendants[n]));return
        for child in children[n]:partition(child)
    partition(tree_root)
    imports=[];manifest={}
    for k,(subroot,ids) in enumerate(groups):
        name=f'{prefix}Leaves{k:03}'
        imports.append('import '+name)
        out[name+'.lean']=(f'import {inc}\n\n'+options+''.join(leaf_blocks[i] for i in ids)).encode()
        manifest[name]={'subtree':subroot,'leaves':[int(names[i]) for i in ids],'bytes':len(out[name+'.lean'])}
    assert entry+'.lean' not in out
    out[entry+'.lean']=('\n'.join(imports)+'\n\n'+options+join).encode()
    info={'entry':entry,'context':inc,'namespace':namespace,'original':source.name,'original_sha256':sha(source.read_bytes()),
          'leaf_modules':len(groups),'leaves':len(leaf_blocks),'modules':manifest,
          'file_sha256':{k:sha(v) for k,v in out.items()}}
    out['manifest.json']=(json.dumps(info,indent=2)+'\n').encode()
    destination.mkdir(parents=True,exist_ok=True)
    raw=io.BytesIO()
    with tarfile.open(fileobj=raw,mode='w',format=tarfile.USTAR_FORMAT) as tar:
        for file,content in sorted(out.items()):
            (destination/file).write_bytes(content)
            m=tarfile.TarInfo(file);m.size=len(content);m.mode=0o644;m.mtime=0;tar.addfile(m,io.BytesIO(content))
    archive=destination.with_name(destination.name+'.tar.xz')
    b=lzma.compress(raw.getvalue(),preset=6);archive.write_bytes(b)
    archive.with_suffix('.xz.b64').write_bytes(base64.b64encode(b)+b'\n')
    print(json.dumps({'archive':str(archive),'bytes':len(b),'sha256':sha(b),'entry':entry,'independent_jobs':len(groups),'leaves':len(leaf_blocks)}),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source',type=Path);ap.add_argument('destination',type=Path)
    ap.add_argument('--prefix',required=True);ap.add_argument('--entry',required=True)
    ap.add_argument('--leaves',type=int,default=20);ap.add_argument('--bytes',type=int,default=120000)
    args=ap.parse_args();assert args.leaves>0 and args.bytes>0
    split(args.source,args.destination,args.prefix,args.entry,args.leaves,args.bytes)
