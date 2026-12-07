"""Check small subtrees separately and assemble the universal right-side bound."""
def prove(plan,stock,build):
    parts,tokens = plan["partitions"],plan["codes"]
    assert plan["target"] == 19 and plan["fixed"] == "32538672236544" and len(tokens) == plan["nodes"] == 23025
    module,namespace,word = "EightSite","Erdos142Interval90.EightSite",int(plan["fixed"])
    def emit(name,imports,body):
        rows = ["import "+i for i in imports]+["","namespace "+namespace,
            "open FourTermInterval Erdos142Interval90.PhysicalMaskedDecision",
            "open Erdos142Interval90.PhysicalDecision","set_option maxHeartbeats 0","set_option maxRecDepth 65536",""]
        (build/(name+".lean")).write_text("\n".join(rows+body+["end "+namespace,""]),encoding="utf-8",newline="\n")
        stock.kernel(build,name)
    assert all(sum(row)==45 and all(0<n<=20 for n in row) for row in parts)
    emit(module+"Cuts",[module+"Kernel"],[f"def cuts{i:03} : List Nat := {p}" for i,p in enumerate(parts)])
    cursor = 0
    def decode():
        nonlocal cursor
        code = tokens[cursor]
        cursor += 1
        if code >= 32768:
            assert code-32768 < len(parts)
            return (1,code-32768)
        assert 45 <= code < 90
        no,yes = decode(),decode()
        return (no[0]+yes[0],code,no,yes)
    tree = decode()
    assert cursor == len(tokens) == 2*tree[0]-1 and tree[0] == plan["leaves"]
    def expression(node):
        if len(node)==2:
            return f"(.leaf cuts{node[1]:03})"
        return f"(.split {node[1]} {expression(node[2])} {expression(node[3])})"
    chunks = []
    def assemble(node,on,off):
        if node[0] <= 32:
            tag = f"part{len(chunks):04}"
            chunks.append((tag,on,off,node))
            return tag
        _,j,no,yes = node
        left = assemble(no,on,off | (1<<j))
        right = assemble(yes,on | (1<<j),off)
        return f"(fork (j := {j}) (by decide) {left} {right})"
    root = assemble(tree,word,0)
    result = "RightClaim 19"
    pages = []
    for start in range(0,len(chunks),6):
        name = f"{module}Page{start//6:03}"
        lines = []
        for tag,on,off,node in chunks[start:start+6]:
            kind = "Certificate"
            rule = f"checked {tag}Tree 19"
            lines += [f"private def {tag}Tree : {kind} := {expression(node)}",
                      f"theorem {tag} : {result} {on} {off} :=",
                      f"  {rule} {on} {off} (by decide +kernel)"]
        emit(name,[module+"Cuts"],lines)
        pages.append(name)
    emit(module+"Bound",pages,[f"theorem entire_seed : {result} {word} 0 := {root}"])
    return len(chunks),len(pages),len(tokens)
