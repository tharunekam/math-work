"""Authenticate the finite133 hosted receipts, without running Lean or changing Git.

Run beside windows.zip/linux.zip with:
  python audit.py --source-cache /path/to/source-data.json
Omit --source-cache to read the immutable public source references in the manifest.
The cache is an array of manifest rows with an additional exact UTF-8 content field.
"""
import argparse, datetime, hashlib, json, re, zipfile
from pathlib import Path
from urllib.request import urlopen

ap=argparse.ArgumentParser()
ap.add_argument("--source-cache")
ap.add_argument("--pure-objects", help="Optional downloaded artifact 16293572277 ZIP for full object-byte rechecking")
args=ap.parse_args()
root=Path(__file__).resolve().parent
sha=lambda b: hashlib.sha256(b).hexdigest()
blob=lambda b: hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
allowed=["propext","Classical.choice","Quot.sound"]
LEAN="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB="0df444a360eaa60ab8c11dca51a86af692955474"
FORMAL="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ORIGINAL="0d3313fc97013b02f05cfcb4fd1f95a53d9a212e"
FOUR="cb3ebbbcf733e580193808923dcdd887cfe01427"
expected_archives={
"windows":(15669,"4c795975b479e10296ede2f8aa4894d231046a172054e195dfd71ab859ba3f0b"),
"linux":(2427,"54bc66aab8483854d37e750a871d9bbed1f390c56f64cde5f2335562131a13ff")}
files={}; archive_records={}
for kind,(size,digest) in expected_archives.items():
    b=(root/(kind+".zip")).read_bytes()
    assert len(b)==size and sha(b)==digest, (kind,"archive identity")
    with zipfile.ZipFile(root/(kind+".zip")) as z:
        names=z.namelist()
        assert len(names)==len(set(names))
        assert all(not n.startswith("/") and ".." not in Path(n).parts for n in names)
        files[kind]={n:z.read(n) for n in names}
    archive_records[kind]={"bytes":size,"sha256":digest,
        "members":{n:{"bytes":len(v),"sha256":sha(v)} for n,v in files[kind].items()}}
assert len(files["windows"])==38 and len(files["linux"])==12

manifest=json.loads((root/"source-manifest.json").read_text())
cache={r["key"]:r for r in json.loads(Path(args.source_cache).read_text())} if args.source_cache else {}
raw={}; sources=[]
for row in manifest:
    if row["key"] in cache:
        data=cache[row["key"]]["content"].encode()
    else:
        url="https://raw.githubusercontent.com/"+row["repo"]+"/"+row["ref"]+"/"+row["path"]
        data=urlopen(url,timeout=90).read()
    assert blob(data)==row["sha"], (row["key"],"source blob")
    raw[row["key"]]=data.decode()
    sources.append({**row,"bytes":len(data),"sha256":sha(data),"computed_git_blob":blob(data)})
def span(s,start,stop):
    i=s.index(start)
    return s[i:s.index(stop,i)]
def ns(name,imports,body):
    return "".join("import "+i+"\n" for i in imports)+"\nnamespace "+name+"\n\n"+body+"\nend "+name+"\n"
short="R_Erdos1052_erdos_1052_R1"
deep=short+"_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1"
core=["Mathlib.NumberTheory.LucasPrimality","Mathlib.Algebra.Ring.GeomSum",
"Mathlib.Tactic.NormNum.Prime","Mathlib.Tactic.Ring","Mathlib.Data.Nat.Factorization.Divisors",
"Mathlib.Algebra.BigOperators.Ring.Finset","Mathlib.NumberTheory.Divisors"]
modules={
"ResidualImports":"".join("import "+i+"\n" for i in core),
"FormalConjectures/ErdosProblems/1052":ns("Erdos1052",["ResidualImports"],span(raw["formal1052"],"/-- A proper unitary","/--\nAre there only")),
"OMAReductions/"+short:ns("OMA."+short,["FormalConjectures.ErdosProblems.«1052»"],span(raw["parent"],"theorem mem_udiv","theorem prod_primeFactors_pow_self")+span(raw["parent"],"theorem prod_eq_two_mul","-- A unitary perfect n has at most")),
"OMAReductions/"+deep:ns("OMA."+deep,["OMAReductions."+short],"\n\n".join(re.search(r"^theorem "+n+r"\b[\s\S]*?(?=\n\n)",raw["deep"],re.M).group() for n in ["mem_pf","odd_dvd","single_dvd","pair_dvd","fac_one"])),
"Repeated53Levels":"import ResidualImports\n\n"+span(raw["levels"],"namespace Repeated53Levels","theorem pow53_dvd")+"end Repeated53Levels\n",
"UnitaryOrdinaryPaths":raw["ordinary"],"Unitary53OddPaths":raw["oddpaths"]}
for n in ["BinaryResidualTripleExclusions","BinaryLeastPrimeCertificates","BinaryResidualFiniteBound"]:
    modules[n]=raw["original_"+n]
original_order=["ResidualImports","FormalConjectures/ErdosProblems/1052","OMAReductions/"+short,
"OMAReductions/"+deep,"Repeated53Levels","BinaryResidualTripleExclusions","UnitaryOrdinaryPaths",
"Unitary53OddPaths","BinaryLeastPrimeCertificates","BinaryResidualFiniteBound"]
four_order=["BinaryResidualTripleExclusions","BinaryLeastPrimeCertificates","BinaryResidualFiniteBound",
"BinaryFourPrimeFiniteBound","BinaryResidualMultiplicities"]
original_audits=["BinaryResidualFiniteBound.prime_gt_4096","BinaryResidualFiniteBound.prime_gt_4096_of_three",
"BinaryResidualFiniteBound.sixty_five_dvd_of_three","BinaryResidualTripleExclusions.exclusions"]
four_audits=["BinaryFourPrimeFiniteBound.prime_gt_4096","BinaryLeastPrime53.finite_alternatives_unconditional",
"BinaryResidualMultiplicities.exclusions"]
rec={k:json.loads(files["windows"][k+"/receipt.json"]) for k in ["setup","original","four"]}
assert all(v["status"]=="passed" for v in rec.values())
setup=rec["setup"]
assert setup["toolchain"]==LEAN and setup["mathlib"]==MATHLIB and setup["formal"]==FORMAL
assert "version 4.33.1" in setup["lean_version"] and LEAN in setup["lean_version"]
assert setup["packages"]["mathlib"]==MATHLIB and len(setup["packages"])==9
assert setup["release_asset"]["sha256"]=="c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d"
assert [c["label"] for c in setup["commands"]]==["canonical-source-preparation","lean-version","targeted-mathlib-cache"]
expected_original={n:sha(modules[n].encode()) for n in original_order}
assert setup["source_sha256"]==expected_original
assert rec["original"]["source_revision"]==ORIGINAL
assert rec["four"]["source_revision"]==FOUR and rec["four"]["shared_ancestors_revision"]==ORIGINAL
all_commands=[]
for kind,r in rec.items():
    for c in r["commands"]:
        data=files["windows"][kind+"/"+c["log"]]
        assert c["exit"]==0 and sha(data)==c["log_sha256"], (kind,c["label"])
        all_commands.append({"stage":kind,"label":c["label"],"exit":0,"log_sha256":sha(data)})
for kind,order,audits in [("original",original_order,original_audits),("four",four_order,four_audits)]:
    r=rec[kind]
    expected=expected_original if kind=="original" else {n:sha(raw["four_"+n].encode()) for n in order}
    assert r["source_sha256"]==expected
    assert set(r["object_sha256"])==set(order)
    for value in r["object_sha256"].values(): assert re.fullmatch("[0-9a-f]{64}",value)
    assert r["axioms"]=={n:allowed for n in audits}
    assert [c["label"] for c in r["commands"]]==["compile-"+n for n in order]+["axioms"]+["kernel-"+n for n in order]
    audit_text=files["windows"][kind+"/axioms.log"].decode()
    assert audit_text.splitlines()==["'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in audits]
    for n in order:
        c=next(c for c in r["commands"] if c["label"]=="compile-"+n)
        assert files["windows"][kind+"/"+c["log"]]==b"", (kind,n,"compiler diagnostic")
        assert c["argv"][1:3]==["-j1","-DwarningAsError=true"]
        k=next(c for c in r["commands"] if c["label"]=="kernel-"+n)
        text=files["windows"][kind+"/"+k["log"]].decode().replace("«","").replace("»","")
        assert text=="replaying "+n.replace("/",".")+"\n", (kind,n,"kernel target")
        assert k["argv"][1]=="-v"
assert len(all_commands)==35
lf=files["linux"]
assert "version 4.33.1" in lf["compiler.txt"].decode() and LEAN in lf["compiler.txt"].decode()
linux_source_rows={}
for line in lf["source.sha256"].decode().splitlines():
    digest,name=line.split()
    data=raw["linux_"+name[:-5]].encode()
    assert sha(data)==digest
    linux_source_rows[name]=digest
assert len(linux_source_rows)==4
for name in ["compile.log","ExtendedSeed53.compile.log","BinaryResidualFermat.compile.log",
"BinaryResidualLucasCertificates.compile.log","kernel.log","fermat-kernel.log","lucas-certificates-kernel.log"]:
    assert lf[name]==b"", name
factor_names=["BinaryResidualFactors."+n for n in ["split_odd","residue_one","residue_seventeen","split_coprime","normalized_coprime"]]+["BinaryResidualFermat.four_fermat_failures","BinaryResidualFermat.eight_fermat_failures"]
assert lf["axioms.txt"].decode().splitlines()==["'"+n+"' depends on axioms: [propext, Quot.sound]" for n in factor_names]
numeric_names=["BinaryResidualLucas."+p+s for p in ["p2657","p3761"] for s in ["_lower","_upper","_triple_lower","_triple_upper"]]
assert lf["lucas-certificates-axioms.txt"].decode().splitlines()==["'BinaryResidualLucas.exponent_fits' does not depend on any axioms"]+["'"+n+"' depends on axioms: [propext]" for n in numeric_names]
objects=json.loads((root/"pure-object-authentication.json").read_text())
if args.pure_objects:
    object_bytes=Path(args.pure_objects).read_bytes()
    assert len(object_bytes)==objects["bytes"] and sha(object_bytes)==objects["sha256"]
    with zipfile.ZipFile(args.pure_objects) as z:
        observed=[{"path":p.filename,"bytes":p.file_size,"sha256":sha(z.read(p))} for p in z.infolist()]
    assert observed==objects["members"]
assert objects["bytes"]==725322 and objects["sha256"]=="3e472d3fee75c8c578b087a1dbab9e024898e0057a8b84c89f0abef08fd3cef1"
by_name={r["path"]:r for r in objects["members"]}
assert len(by_name)==4
for line in lf["object.sha256"].decode().splitlines():
    digest,name=line.split()
    assert by_name[name]["sha256"]==digest
small_primes=[p for p in range(2,4097) if p%8==1 and all(p%d for d in range(2,int(p**0.5)+1))]
assert len(small_primes)==133
result={"session_id":"sess-20261210-0037-a639","as_of_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
"status":"AUTHENTICATED_HOSTED_RESEARCH_PROOFS",
"scope":"Historical hosted compilation and independent kernel replay of exact research helper sources; not upstream tools/check.sh acceptance or a proof of the parent Erdős problem.",
"windows":{"run":48181665202,"job":147885944088,"head":"352f6bb638fc7af6996da7d6968f80c5906fcc7c","artifact":16293892806,
"stages":["setup","original","four"],"commands_checked":len(all_commands),"all_exits_zero":True,
"original_sources_reconstructed":10,"expanded_sources_authenticated":5,"strict_compilations":15,
"exact_verbose_kernel_replays":15,"original_axiom_targets":original_audits,"expanded_axiom_targets":four_audits},
"linux":{"run":48181341213,"check_job":147884809278,"check_status":"success","head":FOUR,"artifact":16293842173,
"pure_objects_artifact":16293572277,"source_digests_checked":4,"object_digests_checked":3,
"object_binary_rechecked":bool(args.pure_objects),
"axiom_targets_checked":16,"compile_logs_empty":True,
"kernel_evidence":"Three nonverbose leanchecker commands with empty captured logs in the successful set -euo pipefail job.",
"sibling_prime_job":148358473481,"sibling_prime_status":"failure during Set up job; no prime-stage command executed; overall run failure retained"},
"original_module_digests":expected_original,"source_authentication":sources,"commands":all_commands,
"archives":archive_records,"object_artifact":objects,"small_prime_count":len(small_primes),
"remaining":"Parent/registered root theorem and publication are not claimed by this receipt."}
(root/"authentication.json").write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n")
print(json.dumps({"status":result["status"],"windows_commands":35,"source_inputs":len(sources),
"original_modules":10,"expanded_modules":5,"linux_sources":4,"kernel_replays":15,"prime_count":133}))
