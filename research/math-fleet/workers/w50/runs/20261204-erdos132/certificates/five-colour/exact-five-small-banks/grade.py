import json
import hashlib
from pathlib import Path
import subprocess
import tempfile
import os
import sys
import shutil
import re

base=Path(sys.argv[1]).resolve()
runner=base
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=True)
tasks=["ColourProfile","PlanarGram","MixedGram","PatternSoundness","PatternRestriction","ReflectedSparseCore","ReflectedGramCore","ReflectedSparseSoundness","ReflectedGramSoundness","ReflectedBankCore","FiveBank5Part0","FiveBank5Part1","FiveBank5Part2","FiveBank5Part3","FiveBank5Part4","FiveBank5Part5","FiveBank5Part6","FiveBank7Part0","FiveBank7Part1","FiveBank7Part2","FiveBank7Part3","FiveBank7Part4","FiveBank7Part5","ReflectedBankSoundness","SignedFiveSmall","FiveColourEmbeddingCore","FiveColourEmbedding","TenFromEightEmbeddings","TenFromEightPhysical"]
foundation=Path(sys.argv[3]).resolve()
reflection=Path(sys.argv[4]).resolve()
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as loc:
    tmp=Path(loc)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(tmp)]+[str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]))
    version=subprocess.check_output(["lean","--version"],encoding="utf-8").strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    receipt={"lean":version,"modules":[]}
    for name in tasks:
        path=(runner.parent/"hereditary" if name=="ColourProfile" else runner.parent/"labelled-embeddings" if name in ["FiveColourEmbeddingCore","FiveColourEmbedding","TenFromEightEmbeddings","TenFromEightPhysical"] else runner if name in ["ReflectedBankCore","FiveBank5Part0","FiveBank5Part1","FiveBank5Part2","FiveBank5Part3","FiveBank5Part4","FiveBank5Part5","FiveBank5Part6","FiveBank7Part0","FiveBank7Part1","FiveBank7Part2","FiveBank7Part3","FiveBank7Part4","FiveBank7Part5","ReflectedBankSoundness","SignedFiveSmall"] else reflection if name.startswith("Reflected") else foundation)/(name+".lean")
        hashes={"PlanarGram":"9b2bdfaaf9df08fbcb1d3db7b0279e24d04c621359a88fc86f0f19c312f48cf9","MixedGram":"ab62ca8e9994443282811556106ede8b8a6b37b421d9a8b49dd5ff90f0686834","PatternSoundness":"4e2adb7737d1a8a0df474051ae51f709969bd06dcfae267028ade80e40e1c1d6","PatternRestriction":"a0ae1f42ba5fc58791e5c37863cc2e45f352590901ded9358c8c54d2f491bf20"}
        hashes.update({"ReflectedGramSoundness":"aeef57da241cdf51aa736e35709ff53a829b93d345283392c19d4c3f9d462e5c","ReflectedSparseCore":"d7d2fb0e34b1c43da0d2f97da4f55da7225e96dd4313935e28ed6c6ac0274932","ReflectedSparseSoundness":"226127f2f20c534f15f003be2ab41bfeb8b5862337570032cbf6b230147e9d76","ReflectedGramCore":"246c2e7ec351edbc96a752f7fb75e84287c70702e1eb23c7ba3fe14915ea1fc4","ReflectedFiveNumeric":"83ab4712fdee013bc2ba37c4da7b88e213f866447d53f133e8280201cbdc22e9","ReflectedFivePhysical":"d1936c2760fc0ca7a3d16eac521cd652179c156898022a485ad6965ab8584cdf"})
        hashes.update({"ReflectedBankCore":"1e4669ccd3fd37ec6cab1e7fa69d2b9b61464c9a7b394ab27ccb8dbefc3d25f8","ReflectedBankSoundness":"11ccd176abfd7b795e6539edfb0764af645161f099a0b4d792ab2f47b9688224","FiveBank5Part0":"2c52dda6220eb6f155edce73881d711aaea55d2b4ed00d36ff3d931c7e8b3b89","FiveBank5Part1":"fda695f11f3f0e8381800824f757b621233506f0371aebfe1d4b1d72e1e40cf5","FiveBank5Part2":"a5602d4b7522f25c0d8b12cc9925e489800b44a758f26686a13057d8253ab7bd","FiveBank5Part3":"5432069c4022d347b911e3120892d11dbb6801245b8451d7fc4654301fc3d396","FiveBank5Part4":"c6ebdb53bf3085f4180fbe577349c505a6e5dd7c31b27cea84d0ba5ead7b0533","FiveBank5Part5":"14b7b24547f0a8d5e9c2e5a6a1ec9ff1716846d6fa7bc4c2a5bf75e13023e7ba","FiveBank5Part6":"875b4f4b81648a22d8fdca834bc0b1162ab7f5b3ee50e96cf48c74133fb8a40e","FiveBank7Part0":"ddfab76b209ca1e56456c63f384014eba4896d05879d80e1d54cff9cd46b1b4f","FiveBank7Part1":"a8cbb09e33cbafed8d138d708ee460da43c20ca0b2c3a0e061f131830d9f2eac","FiveBank7Part2":"7a23598c1e304493f90124d3979efaea7f4f5a5662f871fe4d6fb6580e9066ce","FiveBank7Part3":"fbee437b2884c1dd5676da71cad96fb5f4d32f2501aa7259f495039211ed02ab","FiveBank7Part4":"b69d48034052dbd21895bfbea4835c7a6c52cc63f45a3d31525cc1fa2c69b22e","FiveBank7Part5":"3a86bebc87bfd71f9363c09069e13abc981d197f68070b8ce73ec32244204495","SignedFiveSmall":"852553c626ddb862735c7b531a68569d0a9952a227e0a4ba4a8c134811b19f60"})
        hashes.update({"FiveColourEmbeddingCore":"949e2f2364905763197a7c4e7ef3059388d5ac56cec8a1c6ecc0ab187c2bd9fa","FiveColourEmbedding":"bed0d345ccd9a94e80c5ed9b78ad74a762cd5427e927debdf6749b2bf64a045f","TenFromEightEmbeddings":"e54fa8905e3613cbc4f89c34d3b2b2b5dca33150c9197ab54b14f2d162d4054b","TenFromEightPhysical":"f4ae18e3cf873ac0bbd05b8539f1190abe21ad98bdd376a3aff37290d577c223"})
        hashes["ColourProfile"]="9e860d8ce50077b26310b8dcd3bf5436932f4cb7aa19d15aa181e4ae440f46a2"
        if name in hashes:assert h(path)==hashes[name],(name,h(path),hashes[name])
        shutil.copy2(path,tmp/path.name)
        command=["lean","-j1","-o",name+".olean",path.name]
        proc=subprocess.run(command,cwd=tmp,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
        print(proc.stdout,flush=True)
        (out/(name+".log")).write_text(proc.stdout,encoding="utf-8")
        row={"module":name,"command":command,"source_sha256":h(path),"exit":proc.returncode,"log":proc.stdout}
        if proc.returncode==0:row["object_sha256"]=h(tmp/(name+".olean"))
        receipt["modules"].append(row)
        (out/"kernel.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
        proc.check_returncode()
        if re.search(r"\b(sorry|admit|native_decide|unsafe|axiom)\b",path.read_text(encoding="utf-8")):raise ValueError(name)
        for th in re.findall(r"^#print axioms ([\w.]+)",path.read_text(encoding="utf-8"),re.M):
            matches=[line for line in proc.stdout.splitlines() if "'"+th+"'" in line]
            if len(matches)!=1 or "sorryAx" in matches[0]:raise ValueError((name,th,matches))
            if "depends on axioms:" in matches[0]:
                actual=set(re.findall(r"[\w.]+",matches[0].split("[",1)[1].split("]",1)[0]))
                assert actual<={"Classical.choice","propext","Quot.sound"},matches[0]
            else:assert "does not depend on any axioms" in matches[0],matches[0]
