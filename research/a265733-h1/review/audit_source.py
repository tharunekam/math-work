"""Check certificate grouping, divisor/order, routing, and optionally exact target."""
from csv import DictReader
from hashlib import sha1, sha256
from json import dumps, loads
from pathlib import Path
from re import search, finditer, fullmatch, sub, M, S
from sys import argv

directory=Path(__file__).resolve().parent
src=Path(argv[1])
raw=src.read_bytes()
text=raw.decode()
table=directory.parent/"finite-dev"/"adaptive-moduli.csv"
csv_rows=list(DictReader(table.open()))
n_to_modulus={int(r["n"]):int(r["modulus"]) for r in csv_rows}
assert sha256(table.read_bytes()).hexdigest()==loads((directory/"adaptive-replay.json").read_text())["sha256"]
tree_text=text.split("theorem finite_bound (n : Fin 720) (hn : 4 ≤ n.val) : 1 + surviving n.val ≤ 4*n.val := by\n  have ht := n.isLt\n")[1].split("end A265733Sieve")[0]
tree_lines=iter(x for x in tree_text.splitlines() if x.strip())
embedded={}
def parse(depth):
    line=next(tree_lines)
    prefix="  " if depth==0 else "  "*depth+"· "
    assert line.startswith(prefix), (depth,line)
    body=line[len(prefix):]
    if match:=fullmatch(r'by_cases h(\d+) : n\.val < (\d+)',body):
        assert match[1]==match[2]
        return (int(match[1]),parse(depth+1),parse(depth+1))
    leaf=fullmatch(r'exact at_length \(k := (\d+)\) \(m := (\d+)\) \(by omega\) \(by decide \+kernel\)',body)
    assert leaf,body
    n,m=map(int,leaf.groups())
    assert n not in embedded
    embedded[n]=m
    return n
tree=parse(0)
assert list(tree_lines)==[]
assert list(embedded)==list(range(4,720)) and embedded==n_to_modulus
depths=[]
for n in range(4,720):
    node=tree
    depth=0
    while isinstance(node,tuple):
        cut,left,right=node
        node=left if n<cut else right
        depth+=1
    assert node==n
    depths.append(depth)
options=[line.strip() for line in text.splitlines() if line.strip().startswith("set_option")]
assert options==["set_option maxRecDepth 50000 in","set_option maxHeartbeats 0 in"]
assert text.count("by decide +kernel")==716
assert not search(r"^private theorem block\d+",text,M)
assert "private theorem checked_row {n m : ℕ} (h : passes n m = true)" in text
assert "private theorem at_length {n k m : ℕ} (e : n = k) (h : passes k m = true)" in text
combined='theorem OMA.solution' in text
report={
    "reviewed_source":src.name, "sha256":sha256(raw).hexdigest(),
    "adaptive_moduli_csv_sha256":sha256(table.read_bytes()).hexdigest(), "finite_certificate_declaration_count":1, "certified_leaves":len(embedded),
    "lengths_inclusive":[4,719], "row_count":len(embedded),
    "all_embedded_moduli_equal_direct_gcd_audited_table":True,
    "all_716_dispatch_paths_reach_exact_length":True, "decision_tree_depth_range":[min(depths),max(depths)],
    "max_depth_options_scoped":all(line.strip().endswith(' in') for line in text.splitlines() if line.strip().startswith('set_option')),
    "assembled_source":combined
}
if combined:
    assert text.splitlines()[0]=='import OMAReductions.R_oeis_a265733_R1'
    assert len(list(finditer(r'theorem OMA\.solution\s*:\s*OMA\.R_oeis_a265733_R1\.H1\s*:=',text)))==1
    lit=int(search(r'def modulus\s*:\s*ℕ\s*:=\s*(\d+)',text)[1])
    factors=[int(x) for x in search(r'change p\.Coprime \(([^)]+)\)',text)[1].split('*')]
    arithmetic=loads((directory/"independent-replay.json").read_text())
    assert factors==arithmetic["sieve_251_primes"] and lit==int(arithmetic["sieve_251_prime_product"])
    code=sub(r"/-.*?-/", "",text,flags=S)
    code=sub(r"--.*", "",code)
    assert not search(r"\b(sorry|admit|axiom|axioms|sorryAx|unsafe|opaque|partial|native_decide|implemented_by|extern|initialize|macro|theorem OMA.disproof)\b",code)
    assert [m[1] for m in finditer(r"^namespace (\S+)",code,M)]==["A265733Sieve"]*2
    assert [m[1] for m in finditer(r"^end (\S+)",code,M)]==["A265733Sieve"]*2
    assert len(list(finditer(r"^import ",code,M)))==1
    assert search(r"theorem OMA.solution : OMA.R_oeis_a265733_R1.H1 := by\s+intro n hn hlt _\s+have hn720 : n < 720 := hlt\s+exact \(A265733Sieve.card_bound n hn\).trans\s+\(A265733Sieve.finite_bound ⟨n, hn720⟩ hn\)\s*$",code)
    assert "98999fa5c80049f5c64c68126e25370ff4d65bf1" in text and "https://oeis.org/A265733" in text
    report.update({"exact_registered_import_and_goal":True, "byte_count":len(raw), "git_blob":sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest(),"symbolic_modulus_and_all_factors_match":True,
            "single_parent_import_and_no_shadowed_parent_namespace":True,"no_explicit_axiom_unsafe_sorry_native_compiler_trust":True,
            "solution_is_card_bound_trans_finite_bound":True,"source_credit_parent_blob_and_original_oeis":True,
            "expository_collision_sentence_pending":"Distinct pairs can map to the same" in text,
            "official_kernel_verdict":"not asserted by this independent source review"})
dest=directory/("assembled-source.json" if combined else "finite-source.json")
dest.write_text(dumps(report,indent=2)+'\n')
print(dumps(report,indent=2))
