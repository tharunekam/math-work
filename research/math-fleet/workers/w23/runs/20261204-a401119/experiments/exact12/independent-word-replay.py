"""Check the proposed Lean evaluator's exact 23-coordinate convolution formula."""
import collections,hashlib,json,pathlib
def bits(a):return [(a>>i)&1 for i in range(12)]
def product(a,b):
    u,v=bits(a),bits(b)
    c=[sum(u[i]*v[j-i] for i in range(12) if 0<=j-i<12)%2 for j in range(23)]
    w=[(c[i]+c[12]+(c[i+13] if i+13<23 else 0))%2 for i in range(12)]
    return sum(bit<<i for i,bit in enumerate(w))
p=pathlib.Path("n12-phi13-witnesses.json"); doc=json.loads(p.read_bytes())
nt=nv=0
for r in doc["rows"]:
    for z,chain in zip(r["six"],r["chains"]):
        for a,b,c in chain:
            assert product(a,b)==c
            nt+=1
    for a,b,y in r["xor_difference_inverses"]:
        assert product(a^b,y)==1
        nv+=1
assert (nt,nv)==(528,120)
result={"scope":"independent exact coefficient replay; no Lean acceptance claim","n":12,"source_data_sha256":hashlib.sha256(p.read_bytes()).hexdigest(),"classes":[r["d"] for r in doc["rows"]],"verified_power_chain_products":nt,"verified_nonzero_difference_products":nv}
pathlib.Path("n12-direct-convolution.json").write_text(json.dumps(result,indent=2)+"\n")
