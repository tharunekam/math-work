#!/usr/bin/env python3
"""Replace dense Farkas leaf checks in frozen fleet stages by sound sparse checks.

Input is one FleetHelpers source directory. Write an alternate FleetHelpers directory,
keeping all model, weight, certificate-tree and dense-context definitions verbatim.
The original leaf and public theorem statements stay intact.
"""
import argparse
import hashlib
import json
import os
import re
import tempfile
from pathlib import Path

ID = r"[A-Za-z][A-Za-z0-9_]*"
TERMS = re.compile(r"^(?:private )?def t(\d+)\s*:=\s*Certificate\.(leaf|split)\s+(.+)$", re.M)
CONTEXTS = re.compile(r"^(?:private )?def cx(\d+)\s*:\s*List Row\s*:=\s*(.+)$", re.M)
LEAF_PROOF = re.compile(
    r"^(?P<decl>(?:private )?theorem v(?P<i>[0-9]+) : check cx(?P=i) t(?P=i) = true :=) by decide \+kernel$",
    re.M,
)
SPARSE_MODULE = "FleetHelpers.SparseNormalized"


def blob(text):
    data = text.encode("utf-8")
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inspect_stage(text):
    namespace = re.search(r"^namespace ([\w.]+)$", text, re.M)
    require(namespace is not None, "Missing namespace")
    require("namespace SparseLeafTable" not in text, "Existing SparseLeafTable namespace")
    terms = {}
    contexts = {}
    for raw, tag, content in TERMS.findall(text):
        i = int(raw)
        require(i not in terms, f"Duplicate term {i}")
        if tag == "leaf":
            packed = re.fullmatch(r"\(weights (\d+) (\d+)\)", content)
            require(packed is not None, "Expected the frozen packed weights syntax at leaf " + raw)
            terms[i] = ("leaf", int(packed[1]))
        else:
            children = re.fullmatch(r"(\d+) t(\d+) t(\d+)", content)
            require(children is not None, "Unsupported split at " + raw)
            terms[i] = ("split", *map(int,children.groups()))
    root = None
    ordered = []
    for raw, expr in CONTEXTS.findall(text):
        i = int(raw)
        require(i not in contexts, f"Duplicate context {i}")
        if expr == "input model cuts":
            require(root is None, "Expected exactly one original root context")
            root, contexts[i] = i, None
        else:
            m = re.fullmatch(r"(?:splitRow (\d+)|\(splitRow (\d+)\)\.flip) :: cx(\d+)", expr)
            require(m is not None, "Unsupported original context " + raw)
            pos, neg, p = m.groups()
            parent = int(p)
            require(parent in contexts, f"Child {i} precedes its parent")
            contexts[i] = (parent,int(pos or neg),neg is not None)
        ordered.append(i)
    require(terms and root is not None and set(terms)==set(contexts), "Mismatched context/certificate nodes")
    for i, term in terms.items():
        if term[0] == "split":
            _, bit, left, right = term
            require(contexts.get(left)==(i,bit,False) and contexts.get(right)==(i,bit,True),
                    f"Contexts do not bind the children of t{i} to the documented split")
    require(len(contexts)==1+2*sum(t[0]=='split' for t in terms.values()), "Invalid binary tree")
    size = re.search(r"def model : LinkCase :=\s*⟨(\d+),",text)
    moduli = re.search(r"\(w % (\d+),\(w / (\d+)\) % (\d+)\) :: weights n \(w / (\d+)\)",text)
    require(size is not None and moduli is not None, "Unsupported model size or packed decoder")
    radix_i, step_i, radix_w, stride = map(int,moduli.groups())
    require(radix_i==step_i and stride==radix_i*radix_w, "Unexpected packed-weight stride")
    leaves={i for i,t in terms.items() if t[0]=='leaf'}
    # Every box, budget, indicator and degree row has norm <= max(1, model.size).
    # This bound selects a candidate radix. The Lean fastCheck still verifies the
    # actual combined norm, key, and strict constant for every certificate.
    bound=max(1,int(size[1]))*max(terms[i][1] for i in leaves)*(radix_w-1)
    radix=1<<max(1,bound.bit_length())
    return namespace[1],contexts,ordered,root,leaves,radix


def alignments(order, contexts, root, radix, private):
    prefix = "private " if private else ""
    lines = [
        "namespace SparseLeafTable",
        "open FleetHelpers.PackedDual FleetHelpers.SparseContext FleetHelpers.SparseOrdered",
        "",
        f"{prefix}def radix : Nat := {radix}",
        f"{prefix}def pc{root} := FleetHelpers.SparseNormalized.table radix model cuts",
        f"{prefix}theorem aligned{root} : cx{root}.map (describe radix) = pc{root} :=",
        "  FleetHelpers.SparseNormalized.table_eq radix model cuts",
    ]
    for i in order:
        if i==root:
            continue
        parent, index, flipped=contexts[i]
        head=f"⟨-1,((radix ^ {index} : Nat) : Int),1⟩" if flipped else f"⟨0,-((radix ^ {index} : Nat) : Int),1⟩"
        lemma="describe_split_flip" if flipped else "describe_split"
        lines += [
            "",
            f"{prefix}def pc{i} : List Summary := {head} :: pc{parent}",
            f"{prefix}theorem aligned{i} : cx{i}.map (describe radix) = pc{i} := by",
            f"  simp only [cx{i}, pc{i}, List.map_cons, {lemma}, aligned{parent}]",
        ]
    return "\n".join(lines+["","end SparseLeafTable",""])


def rewrite_leaves(text, expected, seen):
    def replacement(m):
        i=int(m["i"])
        require(i in expected and i not in seen,f"Unexpected or duplicate original leaf v{i}")
        seen.add(i)
        return (f'{m["decl"]} by\n  unfold t{i}\n'
                f'  exact FleetHelpers.PackedDual.certify SparseLeafTable.radix cx{i} '
                f'SparseLeafTable.pc{i} _ SparseLeafTable.aligned{i} (by decide +kernel)')
    return LEAF_PROOF.sub(replacement,text)


def rewrite(src, dest, stem):
    src, dest=Path(src).resolve(), Path(dest).resolve()
    require(src!=dest,"Choose a distinct output directory")
    require(re.fullmatch(ID,stem) is not None,"Invalid module stem")
    dest.mkdir(parents=True, exist_ok=True)
    incoming={};outgoing={};sequence=[];pending={}
    def read(name):
        text=(src/(name+".lean")).read_text()
        incoming[name]=blob(text)
        return text
    def write(name,text):
        path=dest/(name+".lean")
        require(not path.exists() or path.read_text()==text,"Different existing output: "+str(path))
        pending[path]=text;outgoing[name]=blob(text);sequence.append(name)
    split=(src/(stem+"Data.lean")).is_file()
    data=read(stem+"Data" if split else stem)
    namespace,contexts,order,root,leaves,radix=inspect_stage(data)
    seen=set()
    additions=alignments(order,contexts,root,radix,not split)
    if split:
        data_name,cache_name=stem+"Data",stem+"Sparse"
        write(data_name,data)
        write(cache_name,f"import FleetHelpers.{data_name}\nimport {SPARSE_MODULE}\n\nnamespace {namespace}\n"
              "set_option Elab.async false\nset_option maxRecDepth 24000\nset_option maxHeartbeats 16000000\n\n"
              +additions+f"\nend {namespace}\n")
        for file in sorted(src.glob(stem+"Leaf*.lean")):
            require(re.fullmatch(re.escape(stem)+r'Leaf[0-9]+',file.stem) is not None, "Unexpected leaf filename")
            text=read(file.stem)
            original=f"import FleetHelpers.{data_name}\n"
            require(text.count(original)==1, "Missing exact original leaf dependency "+file.name)
            leaf=rewrite_leaves(text,leaves,seen)
            require(text!=leaf,"No concrete leaf proof in "+file.name)
            write(file.stem,leaf.replace(original,f"import FleetHelpers.{cache_name}\n",1))
        write(stem,read(stem))
    else:
        first=LEAF_PROOF.search(data)
        require(first is not None,"Missing standalone closed leaf check")
        text=data[:first.start()]+additions+"\n"+data[first.start():]
        write(stem,"import "+SPARSE_MODULE+"\n"+rewrite_leaves(text,leaves,seen))
    require(seen==leaves,"Missing original leaf proofs: "+str(sorted(leaves-seen)))
    # Validate every source and leaf before creating any files. Concurrent writers
    # can only share byte-identical outputs. A partial disk write never becomes a module.
    for path,text in pending.items():
        if path.exists():
            require(path.read_text()==text,"Different existing output: "+str(path))
            continue
        with tempfile.NamedTemporaryFile(dir=dest,prefix=".sparse-",delete=False) as tmp:
            tmp.write(text.encode("utf-8"))
            tmpname=Path(tmp.name)
        try:
            try:
                os.link(tmpname,path)
            except FileExistsError:
                require(path.read_text()==text,"Concurrent different output: "+str(path))
        finally:
            tmpname.unlink()
    return {'problem_stage':stem,'mode':'split' if split else 'standalone','root':root,
            'root_namespace':namespace,'radix':radix,'node_count':len(contexts),'checked_leaf_count':len(seen),
            'replacement_primitive':'FleetHelpers.PackedDual.certify','input_git_blobs':incoming,
            'output_git_blobs':outgoing,'compile_order':sequence}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source_directory',type=Path)
    p.add_argument('destination_directory',type=Path)
    p.add_argument('stage')
    args=p.parse_args()
    print(json.dumps(rewrite(args.source_directory,args.destination_directory,args.stage),indent=2))
