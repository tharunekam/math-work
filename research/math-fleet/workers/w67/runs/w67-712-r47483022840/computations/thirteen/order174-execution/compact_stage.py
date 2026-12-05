"""Retain exact witness declarations while controlling certificate-module size."""
from pathlib import Path
import re
import tempfile
from materialize_degree_frontier import split
from sparse_rewrite import inspect_stage, rewrite


def assert_ok(check, message):
    if not check:
        raise ValueError(message)


def write(folder, stem, text):
    p=folder/(stem+".lean")
    if p.exists():
        assert_ok(p.read_text()==text, "Conflicting existing module "+stem)
    else:
        p.write_text(text)


def chunks(items, width):
    for start in range(0,len(items),width):
        yield items[start:start+width]


def partition_definitions(text, first_pattern, final_suffix, initial_prefix,
                          repeated_header, folder, outer, width):
    """Split before whole declarations, keeping every original declaration body verbatim."""
    prefix, suffix=text.rsplit(final_suffix,1)
    assert_ok(not suffix.strip(), "Unknown source trailer")
    found=list(re.finditer(first_pattern,prefix,re.M))
    assert_ok(bool(found), "No declarations in "+outer)
    lead=prefix[:found[0].start()]
    normalized=initial_prefix(lead)
    parts=[prefix[m.start():found[j+1].start() if j+1<len(found) else len(prefix)] for j,m in enumerate(found)]
    assert_ok(lead+"".join(parts)+final_suffix+suffix==text, "Source declaration boundary mismatch")
    last=None
    for group_id,group in enumerate(chunks(parts,width)):
        name=f"{outer}Chunk{group_id:03d}"
        headers=normalized if last is None else f"import FleetHelpers.{last}\n\n"+repeated_header
        write(folder,name,headers+"".join(group).rstrip()+"\n\n"+final_suffix+"\n")
        last=name
    write(folder,outer,f"import FleetHelpers.{last}\n")


def build_stage(raw,stem,output,threshold=16,leaf_width=8,data_width=128,sparse_width=64):
    assert_ok(min(threshold,leaf_width,data_width,sparse_width)>0,"Expected positive group sizes")
    output.mkdir(parents=True,exist_ok=True)
    namespace,contexts,order,root,leaves,radix=inspect_stage(raw)
    assert_ok(namespace=="FleetHelpers."+stem,"Mismatched certificate namespace")
    ending="end "+namespace
    with tempfile.TemporaryDirectory() as d:
        src=Path(d)/"source";dst=Path(d)/"target";src.mkdir()
        if len(leaves)<=threshold:
            write(src,stem,raw);rewrite(src,dst,stem)
            write(output,stem,(dst/(stem+".lean")).read_text())
            result="standalone"
        else:
            for module,text in split(raw,stem).items():
                if module!=stem+"CoreShape":
                    write(src,module,text)
            rewrite(src,dst,stem)
            def read(name):
                return (dst/(name+".lean")).read_text()
            data=read(stem+"Data")
            first=data.index("namespace "+namespace)
            opts=data[first:data.index("def oldVertices")]
            partition_definitions(data,r"^def (?:t|cx)\d+\b",ending,lambda s:s,opts,output,stem+"Data",data_width)
            sparse=read(stem+"Sparse")
            first=sparse.index("namespace "+namespace)
            reuse=sparse[first:sparse.index("def radix :")]
            tail="end SparseLeafTable\n\n"+ending
            partition_definitions(sparse,r"^def pc\d+\b",tail,lambda s:s,reuse,output,stem+"Sparse",sparse_width)
            files=sorted(dst.glob(stem+"Leaf*.lean"))
            assert_ok(len(files)==len(leaves),"Missing original sparse leaf modules")
            blocks=[];ids=set();owner={}
            for j,files_in_group in enumerate(chunks(files,leaf_width)):
                name=f"{stem}LeafBlock{j:04d}"
                blocks.append(name)
                bodies=[];header=None
                for f in files_in_group:
                    text=f.read_text();m=re.search(r"^theorem v(\d+) : check ",text,re.M)
                    assert_ok(m is not None and int(m[1]) not in ids,"Unexpected numerical witness")
                    ids.add(int(m[1]));owner[int(m[1])]=name;h=text[:m.start()]
                    assert_ok(header is None or header==h,"Distinct leaf headers")
                    header=h;body=text[m.start():]
                    body,trailing=body.rsplit(ending,1)
                    assert_ok(not trailing.strip() and body.count("theorem v")==1,"Unexpected leaf trailer")
                    bodies.append(body.rstrip())
                write(output,name,header+"\n\n".join(bodies)+"\n\n"+ending+"\n")
            assert_ok(ids==leaves,"Exact certificate coverage failure")
            combined=read(stem);pos=combined.index("namespace "+namespace)
            imports=combined[:pos]
            expected={f"import FleetHelpers.{f.stem}" for f in files}
            assert_ok({x for x in imports.splitlines() if x.strip()}==expected,"Unexpected original imports")
            start=combined.index("private theorem v",pos);end=combined.index("\ntheorem reject ",start)
            head=combined[pos:start];proofs=combined[start:end].strip().splitlines()
            for block,lines in enumerate(chunks(proofs,64)):
                mod=f"{stem}BranchBlock{block:04d}";deps=set();statements=[]
                for ln in lines:
                    m=re.fullmatch(r"private theorem v(\d+) : check cx\1 t\1 = true := Bool.and_eq_true_iff.mpr ⟨v(\d+),v(\d+)⟩",ln)
                    assert_ok(m is not None,"Unexpected branch proof")
                    new,a,b=map(int,m.groups())
                    assert_ok(new not in owner and a in owner and b in owner,"Unbound internal certificate child")
                    deps.update({owner[a],owner[b]}-{mod});owner[new]=mod
                    statements.append(ln.removeprefix("private "))
                imports="".join("import FleetHelpers."+dep+"\n" for dep in sorted(deps))
                write(output,mod,imports+"\n"+head+"\n".join(statements)+"\n\n"+ending+"\n")
            assert_ok(set(owner)==set(contexts),"Missing internal node")
            write(output,stem,f"import FleetHelpers.{owner[root]}\n\n"+head+combined[end:])
            result="bounded"
    return {"case":stem,"mode":result,"nodes":len(order),"leaves":len(leaves),"radix":radix}
