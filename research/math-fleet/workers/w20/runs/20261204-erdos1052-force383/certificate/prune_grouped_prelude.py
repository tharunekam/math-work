"""Drop unreachable ordinary declarations from a frozen certified-search prelude.

The plan and target declaration are immutable. A conservative name graph
matches both qualified and unqualified occurrences, retaining all homonyms.
Structure, inductive, instance, attributed, and external declarations are never
removed. Lean compilation remains the authority on dependency completeness.
"""
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import hashlib
import json
import re
import shutil

import assemble_solution as common


ROOT = common.ROOT
PLAN = "namespace FleetCertificate.ForestChunks\n"
FROZEN = ROOT / "assembled/both-grouped-bounded-packed-96-cached-shared100-slices"
EXPECTED = "39112b5f2234a753d1a7373784bb710e850232a88f0976792f2427aa1061348f"
PACKETS = ROOT.parent / "verifier-w20"
COMMAND = re.compile(
    r"^(?:(?:private|protected|noncomputable|nonrec|local)\s+)*"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|instance|example|"
    r"set_option|section|namespace|end|open|attribute|variable|import|#print)"
    r"\b[ \t]*(?P<name>[^\s:({\[⦃]*)", re.M)
WORD = re.compile(r"[A-Za-z_][A-Za-z_0-9']*")


@dataclass
class Declaration:
    full_name: str
    kind: str
    start: int
    end: int
    body: str
    signature: str

    @property
    def stem(self):
        return self.full_name.split(".")[-1]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def declarations(source):
    boundary = source.index(PLAN)
    masked, _ = common.lexical_transform(source[:boundary],mask=True)
    if re.search(r"(?m)^\s*@\[",masked):
        raise ValueError("Preserve attributed declarations explicitly before pruning this prelude")
    events = list(COMMAND.finditer(masked))
    namespaces = []
    found = []
    previous_end = 0
    options_start = None
    for i,event in enumerate(events):
        kind = event["kind"]
        name = event["name"]
        next_start = events[i+1].start() if i+1<len(events) else boundary
        active = masked[event.start():next_start].rstrip()
        last_active = event.start()+len(active)
        end = source.find("\n",last_active,next_start)
        end = next_start if end < 0 else end+1
        if kind in ("namespace","section"):
            namespaces.append(name if kind=="namespace" else "")
        elif kind=="end":
            if namespaces:
                namespaces.pop()
        elif kind=="set_option":
            if options_start is None:
                options_start = event.start()
        elif kind in ("theorem","lemma","def","abbrev"):
            start = options_start if options_start is not None else event.start()
            # Attach a declaration's doc comment to exactly that declaration.
            if not masked[previous_end:start].strip():
                if "/--" in source[previous_end:start]:
                    start = previous_end
            full_name = ".".join(s for s in [*namespaces,name] if s)
            body = active[event.end()-event.start():]
            found.append(Declaration(full_name,kind,start,end,body,
                digest(active.encode())))
        if kind!="set_option":
            options_start=None
        previous_end=end
    return found


def keep_set(source,decls):
    # External terms include all structures and their generated projections,
    # notation scopes, the complete plan, and the exact final theorem.
    masked, _ = common.lexical_transform(source,mask=True)
    names=defaultdict(list)
    for i,d in enumerate(decls):
        names[d.stem].append(i)
    outside=[]
    offset=0
    for d in decls:
        assert offset<=d.start
        outside.append(masked[offset:d.start])
        offset=d.end
    outside.append(masked[offset:])
    seen=set()
    todo=[i for w in WORD.findall(" ".join(outside)) for i in names.get(w,())]
    # Preserve the factored proper-divisor decision table as a complete unit.
    todo.extend(i for i,d in enumerate(decls) if d.full_name.startswith("W20ShortFactorDispatch."))
    while todo:
        i=todo.pop()
        if i not in seen:
            seen.add(i)
            for w in set(WORD.findall(decls[i].body)):
                todo.extend(j for j in names.get(w,()) if j not in seen)
    return seen


def remove(source, selected):
    parts=[]
    offset=0
    for d in selected:
        parts.append(source[offset:d.start])
        offset=d.end
    parts.append(source[offset:])
    return "".join(parts)


def prune_prelude(source):
    """Recompute the dependency closure for this candidate's actual predicates."""
    decls=declarations(source)
    retained=keep_set(source,decls)
    dropped=[d for i,d in enumerate(decls) if i not in retained]
    pruned=remove(source,dropped)
    tail=source[source.index(PLAN):]
    assert pruned[pruned.index(PLAN):]==tail
    return pruned,dropped


def main():
    frozen=(FROZEN/"proof.lean").read_bytes()
    assert digest(frozen)==EXPECTED
    source=frozen.decode()
    pruned,dropped=prune_prelude(source)
    tail=source[source.index(PLAN):]
    data=pruned.encode()
    dest=FROZEN.with_name(FROZEN.name+"-pruned")
    dest.mkdir(exist_ok=True)
    (dest/"proof.lean").write_bytes(data)
    removed=[{"name":d.full_name,"kind":d.kind,"body_sha256":d.signature,
              "bytes":len(source[d.start:d.end].encode())} for d in dropped]
    manifest={"status":"UNVERIFIED_EXACT_ASSEMBLY","frozen_parent_sha256":EXPECTED,
        "source_bytes":len(data),"source_sha256":digest(data),"bytes_recovered":len(frozen)-len(data),
        "remaining_size_bytes":common.LIMIT-len(data),"immutable_full_plan_and_target_sha256":digest(tail.encode()),
        "removed":removed,"static_screen":common.static_checks(pruned),"exact_target_acceptance":False}
    (dest/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")

    template=PACKETS/"sibling-slices-96-smoke"
    smoke=(template/"probe.lean").read_text()
    keys={d.signature for d in dropped}
    removed_smoke=[d for d in declarations(smoke) if d.signature in keys]
    # The research prelude has extra axiom reports. Suppress only reports
    # naming removed declarations; all surviving reports remain meaningful.
    omitted_names={d.full_name for d in dropped}
    smoke=remove(smoke,removed_smoke)
    smoke="".join(line for line in smoke.splitlines(keepends=True)
        if not (line.startswith("#print axioms ") and line.split()[-1] in omitted_names))
    sm=smoke.encode()
    packet=PACKETS/"sibling-slices-96-pruned-smoke"
    packet.mkdir(exist_ok=True)
    (packet/"probe.lean").write_bytes(sm)
    request=json.loads((template/"probe_request.json").read_text())
    request.update(source_sha256=digest(sm),purpose="Kernel-check the pruned sibling-slice prelude and the exact 128-state nested branch.")
    (packet/"probe_request.json").write_text(json.dumps(request,indent=2)+"\n")
    probe_manifest=json.loads((template/"manifest.json").read_text())
    probe_manifest.update(source_bytes=len(sm),source_sha256=digest(sm),exact_parent_sha256=digest(data),
        removed_declarations=len(removed_smoke),omitted_reports_for_removed_declarations=True)
    (packet/"manifest.json").write_text(json.dumps(probe_manifest,indent=2)+"\n")
    for f in ("driver.py","probe_driver.py","elan-init.sh"):
        shutil.copyfile(template/f,packet/f)
    print(json.dumps({"exact":str(dest),"source_bytes":len(data),"source_sha256":digest(data),
        "recovered":len(frozen)-len(data),"removed":len(dropped),"research":str(packet),
        "research_bytes":len(sm),"research_sha256":digest(sm),"research_removed":len(removed_smoke)}))


if __name__=="__main__":
    main()
