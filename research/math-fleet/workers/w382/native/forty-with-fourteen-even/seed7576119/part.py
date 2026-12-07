"""Independently check small subtrees in the kernel and combine their implications."""
def prove(plan, stock, build, ensure_exception=None):
    parts, tokens = plan["partitions"], plan["codes"]
    assert plan["target"] == 39 and len(tokens) == plan["nodes"]
    key,word,winner = plan["parity_prefix"],int(plan["fixed"]),int(plan.get("winner",0))
    assert (winner == 0) == (key != 7562603)
    module = f"Seed{key}"
    namespace = "Erdos142Interval90.WholeMask." + module
    if winner:
        assert winner == 1146621549512987051826419431
        ensure_exception()
    def emit(name, imports, body):
        lines = ["import "+n for n in imports]+["","namespace "+namespace,
                 "open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask",
                 "open Erdos142Interval90.WholeMask Erdos142Interval90.PhysicalDecision",
                 "open Erdos142Interval90.PhysicalMaskedDecision",
                 *(["open Erdos142Interval90.FourteenPrefixes"] if winner else []),
                 "set_option maxHeartbeats 0", "set_option maxRecDepth 65536", ""]
        (build/(name+".lean")).write_text("\n".join(lines+body+["end "+namespace,""]),
                                           encoding="utf-8",newline="\n")
        stock.kernel(build,name)

    assert all(sum(row)==90 and all(0<n<=20 for n in row) for row in parts)
    emit(module+"Cuts",["FourteenExceptions" if winner else "WholeMask"],
         [f"def cuts{i:03} : List Nat := {p}" for i,p in enumerate(parts)])
    cursor = 0
    def decode():
        nonlocal cursor
        code = tokens[cursor]
        cursor += 1
        if code == 65535:
            assert winner
            return (1,None)
        if code >= 32768:
            assert code-32768 < len(parts)
            return (1,code-32768)
        assert 0 <= code < 90
        no,yes = decode(),decode()
        return (no[0]+yes[0],code,no,yes)
    tree = decode()
    assert cursor == len(tokens) == 2*tree[0]-1 and tree[0] == plan["leaves"]
    def expression(node):
        if len(node)==2:
            if node[1] is None:
                return ".contained"
            kind = "bounded" if winner else "leaf"
            return f"(.{kind} cuts{node[1]:03})"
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
        fork = "fork_except" if winner else "fork"
        return f"({fork} (j := {j}) (by decide) {left} {right})"
    root = assemble(tree,word,0)
    result = f"Except 39 {winner}" if winner else "Claim 39"
    pages = []
    for start in range(0,len(chunks),6):
        name = f"{module}Page{start//6:03}"
        lines = []
        for tag,on,off,node in chunks[start:start+6]:
            kind = "Tree" if winner else "Certificate"
            rule = f"accepts {tag}Tree 39 {winner}" if winner else f"checked {tag}Tree 39"
            lines += [f"private def {tag}Tree : {kind} := {expression(node)}",
                      f"theorem {tag} : {result} {on} {off} :=",
                      f"  {rule} {on} {off} (by decide +kernel)"]
        emit(name,[module+"Cuts"],lines)
        pages.append(name)
    emit(module+"Bound",pages,[f"theorem entire_seed : {result} {word} 0 := {root}"])
    return len(chunks),len(pages),len(tokens)
