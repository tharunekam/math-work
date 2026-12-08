"""Regenerate untrusted sieve hints and all Lean exponent bands from the checked catalogue.

Usage: python generate_catalogue.py source-certificate.json directory
Every proposed divisor or list position is checked inside Lean. The lookup itself is untrusted.
"""
import argparse
import hashlib
import json
from pathlib import Path

BASE = (3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191)
NS = "Erdos1052.Support53791.Catalogue"
CUTOFF = 10**12


def assign_slots(tags):
    for primary in (997, 1009, 1021, 1031, 1033, 1039):
        for size in (8009, 8191, 8209, 9001, 10007, 12007):
            if len({(p % primary, p % size) for p in tags}) == len(tags):
                break
        else:
            continue
        break
    else:
        raise ValueError("No collision-free pair of moduli")
    buckets = [[] for _ in range(primary)]
    for p, tag in tags.items():
        buckets[p % primary].append((p % size, tag))
    shifts, slots, used = [0] * primary, [0] * size, set()
    for bucket in sorted(range(primary), key=lambda i: -len(buckets[i])):
        rows = buckets[bucket]
        shift = next(k for k in range(size) if all((r+k) % size not in used for r, _ in rows))
        shifts[bucket] = shift
        for r, tag in rows:
            index = (r+shift) % size
            slots[index] = tag
            used.add(index)
    assert all(slots[(p % size + shifts[p % primary]) % size] == tag for p, tag in tags.items())
    return shifts, slots


def table(name, values):
    width = max(1, max(values).bit_length())
    words = [sum(n << (i*width) for i, n in enumerate(values[k:k+64]))
             for k in range(0, len(values), 64)]
    source = "private def "+name+" : Array Nat := #[\n  "+",\n  ".join(map(str, words))+"\n]\n"
    return source, width


def generate(data, out):
    assert data["cutoff"] == CUTOFF
    primes = sorted(set(BASE) | {r[0] for r in data["prime_candidates"]})
    assert len(primes) == 305 and len(data["proper_divisors"]) == 4777
    tags = {p: 2*i for i, p in enumerate(primes) if p > 18128}
    for p, d in data["proper_divisors"]:
        assert p not in tags and 1 < d < p and p % d == 0
        tags[p] = 2*d+1
    shifts, values = assign_slots(tags)
    sh, sw = table("offsets", shifts)
    va, vw = table("values", values)
    h = "import Init\n\nnamespace "+NS+"\n\n/-! Untrusted lookup of a proposed divisor or catalogue index for each candidate. -/\n"
    h += sh+"\n"+va+"\nprivate def readWord (words : Array Nat) (width i : Nat) : Nat :=\n  ((words.getD (i/64) 0) >>> (width*(i%64))) &&& (2^width-1)\n\n"
    h += f"def hint (n : Nat) : Nat :=\n  let displacement := readWord offsets {sw} (n%{len(shifts)})\n  readWord values {vw} ((n%{len(values)}+displacement)%{len(values)})\n"
    (out/"Support53791CatalogueHints.lean").write_text(h+"\nend "+NS+"\n")
    lean = "import Support53791CatalogueLookup\n\nnamespace "+NS+"\n\n"
    names=[]
    for i in range(0, len(primes), 16):
        name = f"primeBlock{i//16}"
        lean += f"private noncomputable def {name} : List Nat := {primes[i:i+16]}\n"
        names.append(name)
    lean += "\nnoncomputable def primes : List Nat := "+" ++ ".join(names)+"\n\n"
    lean += """noncomputable def factors : List Nat := primes.drop 6
def cutoff : Nat := 10^12

noncomputable def sieveAt (a b : Nat) : Bool :=
  let s := 2^a * 41^b
  decide (cutoff+1 < s) || allForms (hintAccepts primes) (cutoff+1) s factors

noncomputable def band (k : Nat) : Bool :=
  (List.range 5).all fun i => (List.range 8).all fun j => sieveAt (5*k+i+1) j
"""
    (out/"Support53791CatalogueInputs.lean").write_text(lean+"\nend "+NS+"\n")
    for k in range(8):
        (out/f"Support53791CatalogueBand{k}.lean").write_text("import Support53791CatalogueInputs\n\nnamespace "+NS+"\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem band"+str(k)+" : band "+str(k)+" = true := by decide +kernel\n\nend "+NS+"\n")
    src='import Support53791CatalogueInputs\n\nnamespace '+NS+'\n\n'
    for k, name in ((5,'five'),(8,'eight')):
        src+=f'theorem {name} (f : Nat → Bool) '+ ' '.join(f'(h{i} : f {i} = true)' for i in range(k)) + f' : (List.range {k}).all f = true := by\n'
        src+=f'  have eq : List.range {k} = {list(range(k))} := by decide\n  rw [eq]\n  simp ['+', '.join('h'+str(i) for i in range(k))+']\n\n'
    (out/'Support53791CatalogueFinite.lean').write_text(src+'end '+NS+'\n')
    for k in range(4):
        src='import Support53791CatalogueFinite\n\nnamespace '+NS+'\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'
        for a in range(5*k+1,5*k+6):
            for b in range(8):
                src+=f'private theorem c{a}_{b} : sieveAt {a} {b} = true := by decide +kernel\n'
            src+=f'private theorem row{a} : (List.range 8).all (sieveAt {a}) = true :=\n  eight _ '+ ' '.join(f'c{a}_{b}' for b in range(8))+'\n\n'
        src+=f'theorem band{k} : band {k} = true :=\n  five _ '+' '.join(f'row{a}' for a in range(5*k+1,5*k+6))+'\n\nend '+NS+'\n'
        (out/f'Support53791CatalogueBand{k}.lean').write_text(src)
    forms=set()
    def visit(value, idx):
        if idx == len(primes) or value*primes[idx] > CUTOFF+1:
            p = value-1
            if p>18128:
                tag = values[(p % len(values) + shifts[p % len(shifts)]) % len(values)]
                if tag%2:
                    d=tag//2
                    assert 1<d<p and p%d==0
                else:
                    assert primes[tag//2]==p
                forms.add(p)
            return
        visit(value,idx+1)
        visit(value*primes[idx],idx+1)
    for a in range(1,41):
        for b in range(8):
            s=2**a*41**b
            if s<=CUTOFF+1:
                visit(s,6)
    assert forms==tags.keys()
    return {"forms_above_cutoff_18128":len(forms),"large_prime_positions":295,
            "verified_proper_divisors":4777,"total_catalogue_entries":len(primes)}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    raw=args.source.read_bytes()
    result=generate(json.loads(raw),args.output)
    result["source_sha256"]=hashlib.sha256(raw).hexdigest()
    result["outputs_sha256"]={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(args.output.glob("Support53791Catalogue*.lean"))}
    print(json.dumps(result,indent=2,sort_keys=True))
