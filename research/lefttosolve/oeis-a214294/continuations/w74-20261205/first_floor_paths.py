"""Generate an exact, physically oriented first-floor class predecessor pilot.
The independent archived column-pivot endpoint is compared structurally with
the row transfer. Every intermediate band gets a separate physical row-group
check. The generated Lean still requires kernel execution.
"""
import base64
import functools
import hashlib
import json
import pathlib
import runpy
import sys
import time

def main():
    packet, audit, out = (pathlib.Path(x).resolve() for x in sys.argv[1:4])
    t0 = time.monotonic()
    saved = sys.argv
    sys.argv = [str(audit), str(packet)]
    archived = runpy.run_path(str(audit))
    sys.argv = saved
    spec = runpy.run_path(str(packet / "audit/lower-row-mdd/all-five-bands.py"))
    solver = spec["Lower"]()
    verifier = spec["Band"](solver)
    groups, keys, oldnodes, classes = (archived[x] for x in ("groups","keys","nodes","classes"))
    floor = archived["floor"]
    # Deterministic minimum work, not an invented or symmetry-reduced input.
    eligible = [i for i, (a,b,_,_) in enumerate(classes) if floor(a,4)+floor(b,4)>8]
    i = min(eligible, key=lambda k:(len(groups[keys[k]])+len(keys[k][1]), k))
    seam, suffixes = keys[i]
    words = [
        [p+seam for p in sorted(groups[keys[i]])],
        [tuple(reversed(seam+q)) for q in suffixes],
    ]
    assert all(len(w)==18-side for side,ws in enumerate(words) for w in ws)
    assert all(w[-2:]==(seam if not side else seam[::-1]) for side,ws in enumerate(words) for w in ws)
    archive_roots = classes[i][:2]
    routes = [[], []]
    aggregate = []
    obligations = {}
    negative_control = None

    @functools.lru_cache(None)
    def same(a,b):
        if a%32!=b%32: return False
        u,v=a//32,b//32
        if u<2 or v<2: return u==v
        return all(same(x,y) for x,y in zip(solver.nodes[u],oldnodes[v]))

    def read(root, digits):
        cost = root%32
        n = root//32
        for d in digits:
            if n==0: return 0,cost
            assert n>=2
            x=solver.nodes[n][d]
            cost+=x%32
            n=x//32
        return n,cost

    @functools.lru_cache(None)
    def includes(n,a,b,paid,claimed):
        if n==0: return a!=1 or paid>4 or (b==1 and claimed<=paid)
        if a==0 or paid>4: return True
        if a==b and claimed<=paid: return True
        assert a>=2
        for d in range(4):
            x=solver.nodes[a][d]
            y=solver.nodes[b][d] if b>=2 else 0
            if not includes(n-1,x//32,y//32,paid+x%32,claimed+y%32): return False
        return True

    for side,ws in enumerate(words):
        total=0
        for w in ws:
            seed = src = solver.singleton(*w[:2])
            assert read(seed,tuple(((w[0]>>r)&1)+2*((w[1]>>r)&1) for r in range(17)))==(1,0)
            steps=[]
            for j,p in enumerate(w[2:]):
                dst=solver.step(src,p,4)
                key=(src,dst,p)
                if key not in obligations:
                    ok,visits=verifier.check(src,dst,(p,),4,1200000)
                    assert ok,(side,j,key)
                    obligations[key]=visits
                if negative_control is None and dst:
                    ok,visits=verifier.check(src,0,(p,),4,1200000)
                    assert not ok
                    negative_control={"source":src,"introduced":p,"visits":visits}
                steps.append((1,dst))
                src=dst
            total=solver.minimum(total,src)
            routes[side].append({"word":sum(d<<(2*j) for j,d in enumerate(w)), "seed":seed, "steps":steps})
        assert same(total,archive_roots[side]), ("archive structural mismatch",side)
        aggregate.append(total)
        for route in routes[side]:
            src=route["steps"][-1][1]
            assert includes(17,src//32,total//32,src%32,total%32)
            route["steps"].append((0,total))
    assert negative_control is not None
    assert floor(aggregate[0],4)+floor(aggregate[1],4)>8
    # Retain precisely the complete reachable node closure of all path roots.
    keep={0,1}
    todo=[root//32 for rr in routes for route in rr for root in [route["seed"],*(q for _,q in route["steps"])]]
    while todo:
        n=todo.pop()
        if n in keep: continue
        keep.add(n)
        todo.extend(x//32 for x in solver.nodes[n])
    order=sorted(keep)
    remap={n:k for k,n in enumerate(order)}
    def wire(x): return 32*remap[x//32]+x%32 if x else 0
    nodes=[(0,0,0,0) if n<2 else tuple(wire(x) for x in solver.nodes[n]) for n in order]
    for rr in routes:
        for route in rr:
            route["seed"]=wire(route["seed"])
            route["steps"]=[(w,wire(root)) for w,root in route["steps"]]
    roots=[wire(x) for x in aggregate]
    width=max(1,max(x for row in nodes for x in row).bit_length())
    packed=[sum(x<<(width*d) for d,x in enumerate(row)) for row in nodes]
    assert all((packed[n]>>(width*d))%2**width==v for n,row in enumerate(nodes) for d,v in enumerate(row))
    pieces=["import LowerEndpointPlan\n\nset_option maxRecDepth 65536\nset_option maxHeartbeats 50000000\n\nnamespace CapDP.LowerEndpoint.FirstFloorPilot\nopen OMA.S_oeis_a214294 Packing33Pilot\n"]
    parts=[]
    for at in range(0,len(packed),128):
        name=f"block{at//128}"
        vals=packed[at:at+128]
        pieces.append("private def "+name+" : Array Nat := #[\n  "+",\n  ".join(", ".join(hex(x) for x in vals[j:j+4]) for j in range(0,len(vals),4))+"\n]\n")
        parts.append(name)
    pieces.append("private def blocks : Array (Array Nat) := #["+ ", ".join(parts)+"]\n")
    pieces.append(f"""def access : Access := fun n d =>
  if d≥4 then 0 else
    let z := (blocks[n/128]?.getD #[])[n%128]?.getD 0
    (z >>> ({width}*d))%2^{width}

def mask (m c : Nat) : Nat := (m >>> (2*c))%4

structure Route where
  input : Nat
  seed : Nat
  steps : List (Nat × Nat)

def routeCheck (limit dst : Nat) (p : Route) : Bool :=
  pathCheck access 4 limit (mask p.input) p.seed dst p.steps

private theorem positive {{t : Access}} {{cap limit dst j src w next : Nat}}
    {{m : Nat → Nat}} {{rest : List (Nat × Nat)}}
    (pos : w≠0) (inside : j+w≤limit)
    (pass : LowerBand.Shared.check t w cap (stagesFrom w (maskPad m j w) 17 0)
      [LowerBand.initial src next]=true)
    (tail : planCheck t cap limit m dst rest (j+w) next=true) :
    planCheck t cap limit m dst ((w,next)::rest) j src=true := by
  simp only [planCheck,if_neg pos,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨inside,pass⟩,tail⟩

private theorem unionStep {{t : Access}} {{cap limit dst j src next : Nat}}
    {{m : Nat → Nat}} {{rest : List (Nat × Nat)}}
    (pass : rootIncludes t cap 17 src next=true)
    (tail : planCheck t cap limit m dst rest j next=true) :
    planCheck t cap limit m dst ((0,next)::rest) j src=true := by
  simp only [planCheck,if_pos rfl,Bool.and_eq_true]
  exact ⟨pass,tail⟩
""")
    for side,rr in enumerate(routes):
        tag="west" if side==0 else "east"
        limit=16-side
        root=roots[side]
        names=[]
        for k,route in enumerate(rr):
            name=f"{tag}{k}"
            names.append(name)
            mask=hex(route["word"]); seed=route["seed"]
            steps=route["steps"]
            steptext="["+", ".join(f"({w},{v})" for w,v in steps)+"]"
            pieces.append(f"def {name} : Route := ⟨{mask},{seed},{steptext}⟩\n")
            src=seed
            j=0
            for z,(w,dst) in enumerate(steps):
                chk=f"{name}Step{z}"
                if w:
                    pieces.append(f"""private theorem {chk} :
    LowerBand.Shared.check access {w} 4 (stagesFrom {w} (maskPad (mask {mask}) {j} {w}) 17 0)
      [LowerBand.initial {src} {dst}]=true := by decide
""")
                else:
                    pieces.append(f"private theorem {chk} : rootIncludes access 4 17 {src} {dst}=true := by decide\n")
                src=dst
                j+=w
            assert j==limit and src==root
            pieces.append(f"""theorem {name}Checked : routeCheck {limit} {root} {name}=true := by
  change pathCheck access 4 {limit} (mask {mask}) {seed} {root} {steptext}=true
  unfold pathCheck
  apply Bool.and_eq_true.mpr
  constructor
  · decide
  ·""")
            for z,(w,_) in enumerate(steps):
                pieces[-1]+=(f" refine positive (by decide) (by decide) {name}Step{z} ?_\n   " if w else f" refine unionStep {name}Step{z} ?_\n   ")
            pieces[-1]+=" decide\n"
        pieces.append(f"def {tag} : List Route := ["+", ".join(names)+"]\n")
        pieces.append(f"theorem {tag}Checked : ({tag}.all (routeCheck {limit} {root}))=true := by\n  simp [{tag}, "+", ".join(n+"Checked" for n in names)+"]\n")
    pieces.append(f"""
/-- Exact first-floor class of the unrestricted m6 catalogue. Every physical
mask in the class has a checked route on each side. The theorem remains
conditional on membership in this physical class, not on any native result. -/
theorem exclusion {{F : Family}} (h : IsPacking 33 F)
    (bound : (LowerPhysical.lowerHoles F).card≤8)
    (left : ∃ p∈west, ∀ c, c<18 → mask p.input c=CapDP.BitTransfer.encode (LowerPhysical.pre F false c))
    (right : ∃ p∈east, ∀ c, c<17 → mask p.input c=CapDP.BitTransfer.encode (LowerPhysical.pre F true c)) : False := by
  obtain ⟨l,hl,ml⟩ := left
  obtain ⟨r,hr,mr⟩ := right
  have wl := path_sound h false access 4 (mask l.input)
    (fun c hc => ml c (by simpa [LowerPhysical.width] using hc))
    l.seed {roots[0]} l.steps (List.all_eq_true.mp westChecked l hl)
  have er := path_sound h true access 4 (mask r.input)
    (fun c hc => mr c (by simpa [LowerPhysical.width] using hc))
    r.seed {roots[1]} r.steps (List.all_eq_true.mp eastChecked r hr)
  have a := floor_sound wl
  have b := floor_sound er
  change floor {roots[0]} 4≤LowerPhysical.coreCost F false 16 0 at a
  change floor {roots[1]} 4≤LowerPhysical.coreCost F true 15 0 at b
  have no : 8<floor {roots[0]} 4+floor {roots[1]} 4 := by decide
  have ledger := LowerPhysical.full_lower_ledger F
  omega

end CapDP.LowerEndpoint.FirstFloorPilot
""")
    source="\n".join(pieces)
    out.mkdir(parents=True,exist_ok=True)
    dest=out/"LowerFirstFloorPilot.lean"
    dest.write_text(source)
    receipt={
        "scope":"One complete physically oriented m6 first-floor class, not the global disproof; generated source not yet kernel checked",
        "class_index":i,"seam":seam,"physical_masks":len(words[0])*len(words[1]),
        "left_words":len(words[0]),"right_words":len(words[1]),"archived_roots":archive_roots,
        "root_floors":[floor(x,4) for x in aggregate],"local_roots":roots,
        "physical_band_checks":len(obligations),"band_visits_total":sum(obligations.values()),
        "band_visits_peak":max(obligations.values()),"negative_control":negative_control,
        "node_count":len(nodes),"edge_roundtrip_count":4*len(nodes),"archive_structural_match":True,
        "routes":routes,"source_bytes":dest.stat().st_size,"source_sha256":hashlib.sha256(dest.read_bytes()).hexdigest(),
        "generator_sha256":hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
        "wall_seconds":time.monotonic()-t0,"python":sys.version,
    }
    (out/"first-floor-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print("W74_PILOT_RECEIPT="+json.dumps(receipt,separators=(",",":")),flush=True)
    # Connector-only review can reconstruct exact generated UTF-8 bytes.
    encoded=base64.b64encode(dest.read_bytes()).decode()
    print("W74_PILOT_COUNT="+str((len(encoded)+5999)//6000))
    for at in range(0,len(encoded),6000):
        print("W74_PILOT_CHUNK="+str(at//6000)+":"+encoded[at:at+6000])
    assert receipt["source_bytes"]<=524288
if __name__=="__main__":
    main()
