"""Build controlled release-only samples from the exact registered definition strings."""
import hashlib, pathlib, re, sys
original, grouped, walk, out = map(pathlib.Path, sys.argv[1:])
def git_sha(b):
    return hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
assert git_sha(original.read_bytes())=="9c78093bf412e4fa2a8687225d213d55b94c8525"
assert git_sha(grouped.read_bytes())=="26266e5b14fbd78260401c42014356f39f40b8d5"
orig,fast,wb = (p.read_text(encoding="utf-8") for p in (original,grouped,walk))
def decl(s, head):
    lines=s.splitlines()
    hits=[i for i,l in enumerate(lines) if re.match(re.escape(head)+r"(?:\s|:|\(|$)",l)]
    assert len(hits)==1,(head,hits)
    i=hits[0]; j=i+1
    while j<len(lines) and lines[j][:1].isspace(): j+=1
    return "\n".join(lines[i:j])+"\n"
def collect(source,names):
    return "\n".join(decl(source,n) for n in names)
def build(mode):
    source=orig if mode=="original" else fast
    bm="SierpinskiBitmapRange17"; fam="SierpinskiFiniteRange17"
    blocks=["import Lean","set_option maxRecDepth 20000","set_option maxHeartbeats 40000000",
            "namespace "+bm,collect(source,["def fastBit","def intersection","structure BasisPattern","def basisRow"])]
    if mode!="onepass": blocks.append(decl(source,"def bitMask"))
    blocks+=["end "+bm,"namespace "+fam,collect(source,["private def families","private def fits"])]
    if mode!="original": blocks.extend([collect(source,["private inductive HintRow","private def hintRows","private def findId","private def hintId","private def witnessBank","private def decodeFamily","private theorem decoded_bank","private def matchesHint","def good","private lemma good_cases"]),"#print axioms good_cases"])
    else: blocks.append(decl(source,"def good"))
    blocks+=["end "+fam,"namespace "+bm]
    groups=re.findall(r"^def (pat[0-9]+) :",source,re.M)
    assert len(groups)==20 and len(set(groups))==20
    blocks.append(collect(source,["def stride","def bound","def width"]+["def "+g for g in groups]+["def tables","def bitmap"]))
    if mode=="onepass":
        blocks+=[decl(wb,"def checkSetBits"),decl(wb,"theorem checkSetBits_sound"),"#print axioms checkSetBits_sound",
                 "def verified (r : Nat) : Bool := checkSetBits (fun t => SierpinskiFiniteRange17.good (r+stride*t)) 32 (bitmap r)"]
    else: blocks.append(collect(source,["private def collectPositions","def positions","def verified"]))
    blocks.append(collect(source,["def headMasks","def scan","def prefixMod","def restMasks"]))
    for i in [0,59,119]:
        blocks.extend([decl(source,"private def residuesPart"+str(i)),decl(source,"private theorem checkedPart"+str(i)),"#print axioms checkedPart"+str(i)])
    blocks+=["end "+bm,""]
    return "\n\n".join(blocks).replace("ℕ","Nat").replace("private lemma good_cases","private theorem good_cases")
out.mkdir(exist_ok=True)
for variant in ["original","grouped","onepass"]:
    data=build(variant)
    path=out/(variant+".lean");path.write_text(data,encoding="utf-8")
    print(variant,len(data.encode()),hashlib.sha256(data.encode()).hexdigest())
