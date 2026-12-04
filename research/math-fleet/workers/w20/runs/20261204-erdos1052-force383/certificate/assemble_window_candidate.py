"""Assemble the exact canonical H2 with compact grouped window obligations.

The checker and theorem are unchanged. Only complete ordinary Lean sources are
emitted, and their status stays UNVERIFIED until a pinned receipt exists.
"""
import argparse,gzip,hashlib,json,re
from pathlib import Path
import assemble_solution as canonical
import prune_grouped_prelude as prune
from generate_window_programs import HERE

ROOT=HERE.parent;VER=ROOT.parent/'verifier-w20'
S='''namespace FleetCertificate.WindowForest

open W20WindowFactorDispatch

private abbrev L := leafOKLinearDirect isComposite
private abbrev C := windowChildren isComposite
private abbrev S (s : State) := ¬ Counterexample s
private abbrev E (xs : List State) := ∀ s ∈ xs, S s
private theorem pure_ok : smallPureCheck isComposite = true := by decide +kernel

private theorem one {s : State} (h : S s) : E [s] := by
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact h
private theorem join {xs ys : List State} (a : E xs) (b : E ys) : E (xs++ys) := by
  intro s h
  exact (List.mem_append.mp h).elim (a s) (b s)

private def siblings (xs : List State) (lo len : ℕ) := (xs.drop lo).take len
private def maskChild (s : State) (T : ℕ) (base : List ℕ) (mask : ℕ) : State :=
  let chosen := (base.zipIdx.filter (fun e => mask.testBit e.2)).map Prod.fst
  let spent := (chosen.map (fun e => (e/64+1)/2^(e%64))).prod
  ⟨chosen.map (fun e => e/64) ++ removeCost spent s.tokens,
    s.exponent + (chosen.map (fun e => e%64)).sum,T⟩
private def siblingVector (s : State) (T : ℕ) (base masks : List ℕ) : List State :=
  masks.map (maskChild s T base)

private theorem G (cs : List State) (lo len : ℕ) (data : List ℕ)
    (check : windowPlan L C data (siblings cs lo len) = true := by
      set_option maxRecDepth 100000 in
        set_option maxHeartbeats 0 in
          decide +kernel) : E (siblings cs lo len) :=
  windowPlan_sound Counterexample L C
    (leafOKLinearDirect_sound isComposite (@isComposite_sound) pure_ok)
    (windowChildren_sound isComposite (@isComposite_sound) pure_ok) data _ check

private theorem B (s : State) (T : ℕ) {xs : List State} (h : E xs)
    (check : C s T = some xs := by
      set_option maxRecDepth 100000 in
        set_option maxHeartbeats 0 in
          decide +kernel) : S s := by
  intro bad
  obtain ⟨x,hx,b⟩ := windowChildren_sound isComposite (@isComposite_sound) pure_ok s T xs check bad
  exact h x hx b
'''
def strip(raw):
    processed,_=canonical.lexical_transform(raw)
    return re.sub(r'\n{4,}','\n\n\n','\n'.join(ln.rstrip() for ln in processed.splitlines()
        if not re.match(r'^\s*(?:#|import\b)',ln) and
        not (re.match(r'^\s*set_option\b',ln) and not re.search(r'\bin\s*$',ln)))).strip()+'\n'
def literal(k,inline):
    p=VER/f'window-slices-no281-with281-{k}'/'probe.lean.gz'
    txt=gzip.decompress(p.read_bytes()).decode() if p.exists() else p.with_suffix('').read_text()
    lines=txt[txt.index('private abbrev a0 : State'):]
    lines=lines[:lines.rindex('end FleetCertificate.WindowForest')].splitlines()
    byname={};out=[S]
    for ln in lines:
        if re.match(r'^private abbrev [a-z]',ln):
            out.append(ln)
        elif m:=re.fullmatch(r'private theorem (g[ab]\d+) \{b\} \(w : Validity b\) : Every b \(siblings (\w+) (\d+) (\d+)\) := slice w _ _ _ (\[.*\])',ln):
            name,cs,lo,n,ops=m.groups();term=f'G {cs} {lo} {n} {ops}'
            if inline:byname[name]=term
            else:out.append(f'private theorem {name} : E (siblings {cs} {lo} {n}) := G _ _ _ {ops}')
        elif m:=re.fullmatch(r'private theorem (h[ab]\d+) \{b\} \(w : Validity b\) : ¬b (\w+) := branch w (\w+) (\d+) \((.*)\)',ln):
            name,s,ss,T,term=m.groups();assert s==ss
            term=term.replace('single (','one (')
            term=re.sub(r'\b([gh][ab]\d+) w\b',lambda m:byname.get(m[1],m[1]),term)
            out.append(f'private theorem {name} : S {s} := B _ {T} ({term})')
    out+=['theorem no281_absent : ¬Counterexample no383Initial := ha0',
          'theorem with281_absent : ¬Counterexample with281Initial := hb0','end FleetCertificate.WindowForest','']
    return '\n'.join(out)
def assembly(k,inline):
    roots=literal(k,inline)
    proof=(VER/'window-joined-full/probe.lean').read_text()
    files=['finite-exclusions/FiniteExclusions.lean','finite-exclusions/InitialSupport.lean',
           'finite-exclusions/CanonicalInitialSupport.lean','certificate/window-oracle/WindowFactorDispatch.lean']
    header=f'''import {canonical.IMPORT_MODULE}

/-!
# A terminal-window proof for the force383 reduction

A strict upper bound for the residual Euler product limits the smallest prime.
A second valuation bound applies to every selected successor in an initial
window. The search checks all jointly affordable subsets, using an exact
rational bound on the remaining possible exchange factors.
-/

'''
    parts=[header,strip(proof)]+[strip((ROOT/f).read_text()) for f in files]
    parts += [roots,canonical.exact_solution('FleetCertificate.WindowForest.no281_absent','FleetCertificate.WindowForest.with281_absent')]
    src='\n\n'.join(parts)
    prune.PLAN='namespace FleetCertificate.WindowForest\n';clean,dropped=prune.prune_prelude(src)
    result=dict(status='UNVERIFIED_EXACT_WINDOW_CANDIDATE',checked_kernel=False,limit=k,inline=inline,
                original_bytes=len(src.encode()),pruned_bytes=len(clean.encode()),root_data_bytes=len(roots.encode()),
                source_sha256=canonical.sha(clean.encode()),dropped_unreachable_declarations=len(dropped))
    if len(clean.encode())<=canonical.LIMIT:
        result['preflight']=canonical.static_checks(clean)
        out=ROOT/'assembled'/f'window-slices-both-{k}{"-inline" if inline else ""}'
        out.mkdir(exist_ok=True);(out/'proof.lean.gz').write_bytes(gzip.compress(clean.encode(),mtime=0))
        (out/'manifest.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--limit',type=int,default=32);p.add_argument('--inline',action='store_true');a=p.parse_args();assembly(a.limit,a.inline)
