"""Batch the existing closed certificate propositions. No proof search or Lean execution."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
CLEAN_SHA = "544367fa520bcea713da7d4be6ce6c1dba28d90dc7aecd70f93e1fe1f06e9ce1"
ROW = re.compile(r"^private theorem (h([ab][0-9]+)) : Safe \2 := verifySplit \2 (.+)$", re.M)
GROUP = re.compile(r"\(verifyGroup (c[ab][0-9]+) (\d+) (\d+) (\d+) (\d+)\)")
HELPERS = """
/-- The proposition checked for each recorded group of at most 96 opcodes. -/
private abbrev groupOK (xs : List State) (o c n d : ℕ) : Prop :=
  checkPlan L0 L1 B (decodeOpcodes n d) (siblings xs o c) = true

private theorem checked {P Q : Prop} [Decidable P] (body : P → Q)
    (yes : P := by decide +kernel) : Q := body yes

private theorem groupSafe {xs : List State} {o c n d : ℕ}
    (accepted : groupOK xs o c n d) : Every (siblings xs o c) :=
  block _ _ accepted

"""
def packed_groups(costs):
    """Preserve local order and impose the original 96-opcode ceiling per decision."""
    batches = [[]]
    used = 0
    for i, cost in enumerate(costs):
        if used + cost > 96:
            batches.append([])
            used = 0
        batches[-1].append(i)
        used += cost
    return batches

def projection(var, k, length):
    return var + ".2" * k + (".1" if k + 1 < length else "")

def generate():
    original = (ROOT/"assembled/both-hybrid96-clean/proof.lean").read_bytes()
    assert sha256(original).hexdigest() == CLEAN_SHA
    source = original.decode()
    used, old_groups, restored, mapped, counts = [], [], [], [], Counter()
    def convert(row):
        h, s, body = row.groups()
        matches = list(GROUP.finditer(body))
        assert all(m[1] == "c" + s for m in matches)
        selected = [m.groups() for m in matches]
        old_groups.extend(selected)
        props = [f"B {s} = some c{s}"] + ["groupOK " + " ".join(g) for g in selected]
        costs = [1] + [int(g[3]) for g in selected]
        batches = packed_groups(costs)
        vars_ = {}
        lets = []
        for i, batch in enumerate(batches):
            size = sum(costs[j] for j in batch)
            assert 0 < size <= 96
            used.append(size)
            name = "p" + str(i + 1)
            content = " ∧ ".join(props[j] for j in batch)
            lets.append(f"checked fun {name} : {content} =>")
            for j, item in enumerate(batch):
                vars_[item] = projection(name, j, len(batch))
            mapped.extend(props[j] for j in batch)
        # Use the original composition tree verbatim except for its group proof witnesses.
        counter = iter(range(1, len(props)))
        composed = GROUP.sub(lambda m: "(groupSafe " + vars_[next(counter)] + ")", body)
        recovered = composed
        for i, g in enumerate(selected, 1):
            assert recovered.count("(groupSafe " + vars_[i] + ")") == 1
            recovered = recovered.replace("(groupSafe " + vars_[i] + ")", "(verifyGroup " + " ".join(g) + ")")
        assert recovered == body
        restored.append("private theorem " + h + " : Safe " + s + " := verifySplit " + s + " " + recovered)
        counts[s[0]] += 1
        return ("private abbrev " + h + " : Safe " + s + " := " +
                " ".join(lets) + f" split {s} {composed} {vars_[0]}")
    result = ROW.sub(convert, source)
    assert "\n".join(restored) == "\n".join(m[0] for m in ROW.finditer(source))
    # The original individual default proof arguments are unnecessary after batching.
    left = result.index("/-- Each slice supplies its own kernel decision")
    right = result.index("private def a0 : State", left)
    result = result[:left] + HELPERS + result[right:]
    assert len(restored) == 579 and len(old_groups) == 1193
    assert len(used) == 929 and sum(used) == 46792 and max(used) == 96
    assert len(mapped) == 1772
    return source, result, {"clean_sha256": CLEAN_SHA, "counts_by_root": dict(counts),
         "primitive_checks": len(mapped), "split_checks": len(restored),
         "original_groups": len(old_groups), "conjunction_decisions": len(used),
         "maximum_combined_nodes": max(used), "nodes": sum(used), "reconstructed_every_original_proof_body": True,
         "group_predicates_from_original_unchanged": True,
         "predicate_order_multiset_sha256": sha256("\n".join(mapped).encode()).hexdigest()}

if __name__ == "__main__":
    source, result, metadata = generate()
    size = len(result.encode())
    print("unshortened bytes", size, "delta", size-len(source.encode()))
    if size > 512*1024:
        # Shorten only the four private helpers within the generated forest namespace.
        at = result.index("namespace FleetCertificate.ForestChunks")
        header, forest = result[:at], result[at:]
        shorts = {"groupSafe":"cg","groupOK":"fg","singleton":"sg","siblings":"sliceG","checked":"ck","childVector":"cv","verifySplit":"vs","join":"jn"}
        # The general lemma name occurs as part of List.mem_singleton, not a token.
        for old, new in shorts.items():
            assert not re.search(r"(?<![.\w])"+new+r"(?![.\w])", forest), new
            forest = re.sub(r"(?<![.\w])"+old+r"(?![.\w])", new, forest)
        original_names = re.findall(r"^private def ([ab][0-9]+)(?: : State)? :=", forest, re.M)
        assert len(original_names) == 579
        names = {}
        for i, name in enumerate(original_names):
            names[name] = "u" + str(i)
            names["c"+name] = "v" + str(i)
            names["h"+name] = "e" + str(i)
        assert all(not re.search(r"\b"+v+r"\b",forest) for v in names.values())
        renamed = re.sub(r"\b(?:[ch]?[ab][0-9]+)\b", lambda m: names[m[0]], forest)
        inverse = {v:k for k,v in names.items()}
        assert re.sub(r"\b(?:[uve][0-9]+)\b",lambda m:inverse[m[0]],renamed)==forest
        forest = renamed
        def hexlit(m):
            h = hex(int(m[0]))
            return h if len(h) < len(m[0]) else m[0]
        hexforest = re.sub(r"\b[0-9]{10,}\b", hexlit, forest)
        assert re.sub(r"\b0x[0-9a-f]+\b",lambda m:str(int(m[0],16)),hexforest)==forest
        hexforest = hexforest.replace("The proposition ck for each recorded group", "The proposition checked for each recorded group")
        result = header + hexforest
        metadata["ordinal_bijection"] = True
        metadata["integer_literal_roundtrip"] = True
        metadata["private_helper_names"] = shorts
    size = len(result.encode())
    metadata.update(bytes=size, sha256=sha256(result.encode()).hexdigest(), lint=None, lean=None)
    print(json.dumps(metadata))
    assert size <= 512*1024, size
    d = ROOT/"assembled/both-hybrid96-bounded-conjunction";d.mkdir(exist_ok=True)
    (d/"proof.lean").write_text(result);(d/"manifest.json").write_text(json.dumps(metadata,indent=2)+"\n")
