"""Generate kernel proofs that each stored rule names a signed, unrealizable word."""
from collections import defaultdict
from pathlib import Path
import json
import sys

packet, work = map(Path, sys.argv[1:])
work.mkdir(exist_ok=True, parents=True)

def lines(name):
    return (packet / name).read_text(encoding="utf8").splitlines()

def gram_words(name):
    return [s.partition(":")[0] for s in lines(name) if s and not s.startswith("#")]

def pack(word):
    return sum(int(c) << (3*i) for i,c in enumerate(word))

def conjunction(proofs):
    ps = list(proofs)
    return "⟨" + ", ".join(ps + ["True.intro"]) + "⟩" if ps else "True.intro"

def append_proofs(ps):
    if len(ps) == 1:
        return ps[0]
    mid = len(ps)//2
    return f"(Every.append {append_proofs(ps[:mid])} {append_proofs(ps[mid:])})"

def write(module, imports, body, names):
    hdr = "".join("import " + m + "\n" for m in sorted(set(imports)))
    hdr += "\nset_option maxRecDepth 500000\nset_option maxHeartbeats 0\nnamespace Erdos132.SixPinExcluded\n"
    end = "\nend Erdos132.SixPinExcluded\n" + "".join("#print axioms Erdos132.SixPinExcluded." + n + "\n" for n in names)
    (work / (module + ".lean")).write_text(hdr + "\n".join(body) + end, encoding="utf8", newline="\n")

source = lines("six-pin-pair-direct/sources.txt")
assert len(set(source)) == len(source) == 11151
new = list(dict.fromkeys(lines("six-pin-single-target-words.txt") + lines("six-pin-pair-target-words.txt")))
lower = gram_words("four-hue-seven.gram")
upper = gram_words("anchored-five-hue.gram")
assert (len(new),len(lower),len(upper)) == (5974,5070,510)
mass = [14] * len(upper)
for s in lines("anchored-inclusions.pack"):
    if s and not s.startswith("#"):
        mass[int(s.split()[3])] += 1
weights = [0]*48
buckets = [[] for _ in weights]
for i in sorted(range(len(upper)), key=lambda n: -mass[n]):
    place = min(range(48), key=weights.__getitem__)
    weights[place] += mass[i]
    buckets[place].append(i)

# Earlier files own a word when two independent signed identities are available.
provider = {}
for p, indices in enumerate(buckets):
    for j,i in enumerate(sorted(indices)):
        provider[upper[i]] = ("Upper",p,j)
for i,word in enumerate(lower):
    provider[word] = ("Lower",i//32,i%32)
for i,word in enumerate(new):
    provider[word] = ("Direct",i//24,i)
assert set(source) <= provider.keys()
order = {n*(n-1)//2:n for n in range(4,9)}
ids = defaultdict(list)
source_module = {}
provider_counts = defaultdict(int)
for number,word in enumerate(source):
    kind,page,slot = provider[word]
    module = f"SixPinDenied{kind}{page:03}"
    ids[kind,page].append((number,word,slot))
    source_module[number] = module
    provider_counts[kind] += 1
assert dict(provider_counts) == {"Direct":5974,"Lower":5069,"Upper":108}

for (kind,page),rows in sorted(ids.items()):
    suffix = f"{page:03}"
    module = f"SixPinDenied{kind}{suffix}"
    parent = {"Direct":"SixPinGram","Lower":"FourHueGramPage","Upper":"AnchorObstructionPage"}[kind] + suffix
    body, names = [], []
    for number,word,slot in rows:
        n,k = order[len(word)],1+max(map(int,word))
        name = f"deny{number}"
        names.append(name)
        start = f"theorem {name} : Denied {n} {k} {pack(word)} := by\n"
        signed = f"from_signed (n:={n}) (k:={k}) (by decide)"
        if kind == "Direct":
            ns = "Erdos132.SixPinSigned"
            start += f"  exact {signed} {ns}.src{slot}.cert rfl {ns}.pass{slot}\n"
        else:
            ns = "Erdos132.FourHueRoot" if kind == "Lower" else "Erdos132.AnchorObstructions"
            row = ns+"."+("rows" if kind=="Lower" else "upper")+suffix
            fact = ns+"."+("checked" if kind=="Lower" else "valid")+suffix
            i = f"(⟨{slot},by decide⟩ : Fin {row}.length)"
            start += f"  let cell := {row}.get {i}\n"
            checked = f"(at_index {row} {fact} {i})"
            if kind == "Lower":
                start += f"  exact {signed} cell.2.2 rfl {checked}\n"
            else:
                start += f"  exact {signed} cell.cert rfl ({ns}.checked_of_valid cell {checked})\n"
        body.append(start)
    write(module,["SixPinExcluded",parent],body,names)

roots = json.loads((packet/"six-pin-banks.json").read_text(encoding="utf8"))
rules = defaultdict(lambda: defaultdict(list))
for lower_root in range(0,111,12):
    for s in lines(f"six-pin-star-rules/roots-{lower_root}-{min(110,lower_root+11)}.pack"):
        r,mask,tail,src,sites,hues = (int(t,36) for t in s.split("/"))
        rules[r][mask].append((tail,src,sites,hues))
pairs = defaultdict(list)
for shard in range(1,5):
    for s in lines(f"six-pin-pair-direct/exclusions-{shard}.pack"):
        case,src,sites,hues = s.split("/")
        r,stars,h = case.split(":")
        a,b = map(int,stars.split("."))
        src = int(src,36); word=source[src]
        key = (int(h),order[len(word)],1+max(map(int,word)),pack(word),int(sites,36),int(hues,36))
        pairs[int(r),a,b].append((key,src))
root_pages = []
single_count = pair_count = joins = 0
for r,b in enumerate(roots):
    head, parent = f"SixPinPhysical{r:03}", f"SixPinR{r:03}"
    pages = []; masks = sorted(rules[r])
    # Mirror numeric pages exactly; names are independent of other roots.
    chunks = []; chunk = []; load = 0
    for mask in masks:
        count=len(rules[r][mask])
        if chunk and load+count>300:
            chunks.append(chunk);chunk=[];load=0
        chunk.append(mask);load+=count
    if chunk: chunks.append(chunk)
    for page,chunk in enumerate(chunks):
        name=head+f"Rules{page:02}"; deps=[parent+f"Rules{page:02}"]; body=[]; audit=[]
        for mask in chunk:
            uses=[t[1] for t in sorted(rules[r][mask])]
            deps.extend(source_module[i] for i in uses);single_count+=len(uses)
            th=f"column{r}_{mask}";audit.append(th)
            body.append(f"theorem {th} : columnDenied Erdos132.SixPinRules.gg{r}_{mask} :=\n  " +
                        conjunction(f"deny{i}" for i in uses) + "\n")
        write(name,["SixPinExcluded"]+deps,body,audit);pages.append(name)
    numbers = [(a,t) for a in b["stars"] for t in b["stars"] if a<t]
    pproof = []
    for start in range(0,max(1,len(numbers)),36):
        page = start//36; name = head+f"Pairs{page:02}"; ns="Erdos132.SixPinPairCensus"
        parent_page=f"SixPinPair{r:03}Page{page:02}"; deps=["SixPinExcluded",parent_page]
        keep=[]
        for a,t in numbers[start:start+36]:
            uses = [i for key,i in sorted(pairs[r,a,t])]
            deps.extend(source_module[i] for i in uses); pair_count+=len(uses);joins+=1
            keep.append(conjunction(f"deny{i}" for i in uses))
        decl=f"pairPage{r}_{page}";pproof.append(decl)
        write(name,deps,[f"theorem {decl} : Every joinDenied {ns}.joins{r}_{page} :=\n  " +
             conjunction(keep)+"\n"],[decl]);pages.append(name)
    ns, pp = "Erdos132.SixPinRules","Erdos132.SixPinPairCensus"
    name=head+"Bound"; root_pages.append(name)
    cs,cp,th=f"columns{r}",f"groups{r}",f"case{r}"
    body=[
        f"theorem {cs} : Every columnDenied {ns}.single{r}.columns :=\n  " +
            conjunction(f"column{r}_{mask}" for mask in masks)+"\n",
        f"theorem {cp} : Every joinDenied {pp}.pairBank{r}.groups :=\n  " +
            append_proofs(pproof)+"\n",
        f"theorem {th} : LocalBound {ns}.single{r} {pp}.pairBank{r} :=\n" +
            f"  close rfl {ns}.layout{r} {ns}.complete{r} {pp}.pairChecked{r} " +
            f"Erdos132.SixPinClique.passed{r} {cs} {cp}\n"]
    write(name,["SixPinExcluded","SixPinCliqueData",parent+"All",f"SixPinPair{r:03}All"]+pages,
          body,[cs,cp,th])
assert (single_count,pair_count,joins)==(189566,27858,6149)
print(json.dumps({"distinct_signed_sources":len(source),"providers":dict(provider_counts),
                  "single_rules":single_count,"pair_exclusions":pair_count,"pairs":joins,
                  "root_bounds":len(root_pages)}))
