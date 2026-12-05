"""Split a UTF-8 affine Lean source by actual subtree and stream its reproducible archive."""
import argparse
import hashlib
import io
import json
import lzma
import mmap
from pathlib import Path
import re
import tarfile


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def archive_modules(source, modules, output):
    temp=output.with_suffix('.part')
    with lzma.open(temp,'wb',preset=3) as sink:
        with tarfile.open(fileobj=sink,mode='w|',format=tarfile.USTAR_FORMAT) as tar:
            for name in sorted(modules):
                path=source/name
                member=tarfile.TarInfo(name)
                member.mode=0o644
                member.size=path.stat().st_size
                with path.open('rb') as f:tar.addfile(member,f)
    temp.replace(output)


def split(source,dest,prefix,entry,max_leaves,max_bytes):
    assert max_leaves>0 and max_bytes>0
    for name in [prefix,entry]:assert re.fullmatch(r'[a-zA-Z][a-zA-Z0-9_]*',name)
    dest.mkdir(parents=True,exist_ok=True)
    with source.open('rb') as f,mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as buf:
        head=re.compile(rb'^namespace (W113Vega13\.C\d+(?:Subtree\d+)?)(?:\.N(\d+))?\n',re.M)
        heads=[(m.start(),m[1],int(m[2]) if m[2] else None) for m in head.finditer(buf)]
        assert len(heads)>=3
        ns=heads[0][1]
        assert heads[0][2] is None and heads[-1][2] is None and all(h[1]==ns for h in heads)
        leaves={h[2]:(h[0],nxt[0]) for h,nxt in zip(heads[1:-1],heads[2:])}
        assert None not in leaves and len(leaves)==len(heads)-2
        conclusion=re.compile(rb'^theorem conclusion : AffineWireTree\.Solves t\d+ goal',re.M)
        for start,end in leaves.values():assert conclusion.search(buf,start,end)
        join_start=heads[-1][0]
        refs=re.compile(rb':= N(\d+)\.conclusion$',re.M)
        assert sorted(int(m[1]) for m in refs.finditer(buf,join_start))==sorted(leaves)
        child=re.compile(rb'^theorem solve(\d+) : .* := AffineWireTree\.combine .*? goal solve(\d+) solve(\d+)$',re.M)
        children={int(m[1]):(int(m[2]),int(m[3])) for m in child.finditer(buf,join_start)}
        all_nodes=set(leaves)|set(children)
        roots=all_nodes-{c for pair in children.values() for c in pair}
        assert len(roots)==1 and len(all_nodes)==2*len(leaves)-1
        spans={}
        def measure(n):
            if n in leaves:
                start,end=leaves[n]
                spans[n]=(start,end,1)
            else:
                left,right=children[n]
                a,b,nl=measure(left)
                c,d,nr=measure(right)
                assert b==c and n not in spans
                spans[n]=(a,d,nl+nr)
            return spans[n]
        root=next(iter(roots))
        assert measure(root)==(heads[1][0],join_start,len(leaves))
        groups=[]
        def partition(n):
            a,b,count=spans[n]
            if n in leaves or (count<=max_leaves and b-a<=max_bytes):
                groups.append((n,a,b))
            else:
                for c in children[n]:partition(c)
        partition(root)
        context=prefix+'Contexts'
        (dest/(context+'.lean')).write_bytes(buf[:heads[1][0]])
        options=b'\n'.join(line for line in buf[:heads[0][0]].splitlines() if line.startswith(b'set_option '))+b'\n\n'
        parts={}
        order=iter(leaves.items())
        names=[context+'.lean']
        for i,(node,a,b) in enumerate(groups):
            module=f'{prefix}Leaves{i:03}'
            name=module+'.lean'
            path=dest/name
            with path.open('wb') as out:
                out.write(('import '+context+'\n\n').encode())
                out.write(options)
                out.write(buf[a:b])
            ids=[]
            for leaf,(start,end) in order:
                assert a<=start<end<=b
                ids.append(leaf)
                if end==b:break
            assert len(ids)==spans[node][2]
            names.append(name)
            parts[module]={'subtree':node,'leaves':ids,'bytes':path.stat().st_size}
        assert next(order,None) is None
        name=entry+'.lean'
        with (dest/name).open('wb') as out:
            out.write(('\n'.join('import '+m for m in parts)+'\n\n').encode())
            out.write(options)
            out.write(buf[join_start:])
        names.append(name)
        info={'entry':entry,'context':context,'namespace':ns.decode(),'original':source.name,'original_sha256':sha(source),'leaf_modules':len(parts),'leaves':len(leaves),'modules':parts,'file_sha256':{n:sha(dest/n) for n in names}}
        (dest/'manifest.json').write_text(json.dumps(info,indent=2)+'\n')
    archive=dest.with_name(dest.name+'.tar.xz')
    archive_modules(dest,names+['manifest.json'],archive)
    print(json.dumps({'archive':str(archive),'bytes':archive.stat().st_size,'sha256':sha(archive),'entry':entry,'independent_jobs':len(parts),'leaves':len(leaves)}),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source',type=Path);ap.add_argument('destination',type=Path)
    ap.add_argument('--prefix',required=True);ap.add_argument('--entry',required=True)
    ap.add_argument('--leaves',type=int,default=20);ap.add_argument('--bytes',type=int,default=120000)
    args=ap.parse_args();split(args.source,args.destination,args.prefix,args.entry,args.leaves,args.bytes)
