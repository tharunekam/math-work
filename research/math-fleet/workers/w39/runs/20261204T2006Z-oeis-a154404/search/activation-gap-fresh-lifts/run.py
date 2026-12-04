"""Replay the frozen second-stage CRT plan, then verify every written prime witness."""
from collections import Counter
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]).resolve()
OLD = HERE.parent / "activation-gap-2307t" / "run.py"
PLAN = HERE.parent / "global-phase-rank" / "followup-plan.json"
SPEC = importlib.util.spec_from_file_location("first_activation_gap", OLD)
audit = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(audit)
require, dump = audit.require, audit.dump


def main():
    require(audit.blob(OLD) == "161fab9ca06d728630302241d1a4a06e16b73c98", "audit source changed")
    require(audit.blob(audit.SOURCE) == "b8225b555bc8853041ab137a32f34fb777e925dc", "prime and offset source changed")
    require(audit.blob(PLAN) == "a159cb43fbd3ced74cff5f7db0cab355037c12b5", "plan changed")
    plan = audit.read(PLAN)
    lo, hi = plan["bounds"]
    M, phases = plan["modulus"], plan["phases"]
    old = audit.read(OLD.parent / "selection.json")
    blocked = {p["residue"] for p in old["phases"]}
    require(old["searchBounds"] == plan["bounds"] and set(plan["knownRemovedBaseClasses"]) == blocked,
            "old search interval or recorded exclusions disagree")
    require(plan["parentModulus"] == old["modulus"] and M == old["modulus"]*math.prod(plan["extraPrimes"]),
            "inconsistent parent modulus")
    require(len(phases)==plan["retainedPhases"]==512 and
            len({p["residue"] for p in phases})==len(phases) and 0<=min(p["residue"] for p in phases) and
            max(p["residue"] for p in phases)<M, "non-disjoint normalized phase list")
    pairs = audit.terms(hi-3)
    xs = sorted(pairs)
    require(len(xs)==plan["finiteOffsets"]==2135 and xs[-1]<=lo-3, "fixed eligibility failed")
    buf=[]
    for p in phases:
        r,first,last,N = (p[k] for k in ("residue","first","last","members"))
        require(r%old["modulus"]==p["baseResidue"] and p["baseResidue"] not in blocked,
                "overlap with earlier 15,854,860 terms")
        require(first==lo+(r-lo)%M and N==1+(hi-first)//M and last==first+(N-1)*M, "phase bounds")
        require(sum(math.gcd(r-x,M)==1 for x in xs)==p["unitShifts"],"projection differs")
        buf.append(" ".join(map(str,(M,r,first,last,N,p["unitShifts"])))+"\n")
    require(len({p["baseResidue"] for p in phases})==plan["freshBasesUsed"] and
            sum(p["members"] for p in phases)==plan["total"]==173646, "wrong tested set")
    deconflict=audit.deconflict({"searchBounds":plan["bounds"]})
    deconflict.update(excluded_parent_residues=sorted(blocked),fresh_parent_residues=plan["freshBasesUsed"])
    dump(OUT/"deconfliction.json",deconflict)
    phase_file=OUT/"phases.tsv"
    phase_file.write_text("".join(buf))
    binary=OUT/"short_witness"
    subprocess.run(["g++","-std=c++20","-O3","-march=native",str(HERE/"short_witness.cpp"),"-o",str(binary),"-lcrypto"],check=True)
    with (OUT/"raw.jsonl").open("w") as out,(OUT/"solver.log").open("w") as err:
        subprocess.run([str(binary),str(lo),str(hi),str(phase_file),str(OUT/"witnesses.bin")],
                       stdout=out,stderr=err,check=True)
    binary.unlink()
    rows=[json.loads(l) for l in (OUT/"raw.jsonl").read_text().splitlines()]
    summaries=[r for r in rows if "histogram_clamped" in r]
    low=[r for r in rows if "exact_below_five" in r]
    whole=[r for r in rows if "stream_sha256" in r]
    require(len(whole)==1 and len(summaries)==len(phases) and len(rows)==len(summaries)+len(low)+1,
            "raw record cardinality")
    entire=hashlib.sha256()
    hist=[0]*6
    checked_primes=0
    low_stream={}
    samples=[]
    with (OUT/"witnesses.bin").open("rb") as fp:
        for j,(p,z) in enumerate(zip(phases,summaries),1):
            require(z["phase"]==j and z["modulus"]==M and z["coprime_projection"]==p["unitShifts"] and
                    all(z[k]==p[k] for k in ("first","last","members","residue")), "phase header")
            block=fp.read(audit.ROW.size*p["members"])
            require(len(block)==audit.ROW.size*p["members"] and hashlib.sha256(block).hexdigest()==z["sha256"],
                    "phase stream SHA")
            entire.update(block)
            counts=block[::audit.ROW.size]
            local=[counts.count(i) for i in range(6)]
            require(local==z["histogram_clamped"] and sum(local)==p["members"] and
                    sum(local[:-1])==z["all_offset_rechecks"], "phase histogram")
            hist=[a+b for a,b in zip(hist,local)]
            rng=random.Random(200560490130+j)
            selected={0,p["members"]-1,rng.randrange(1,p["members"]-1)}
            for k,(c,*stored) in enumerate(audit.ROW.iter_unpack(block)):
                n=p["first"]+k*M
                idx=stored[:c]
                require(c<=5 and len(set(idx))==c and all(i<len(xs) for i in idx) and
                        all(i==65535 for i in stored[c:]),"malformed witness indices")
                require(all(audit.prime(n-xs[i]) and n-xs[i]>2 and (n-xs[i])%2==1 for i in idx),
                        "independent first-twelve-bases test rejected a recorded witness")
                checked_primes+=c
                if c<5:
                    low_stream[n]=(j,c)
                if k in selected:
                    w=audit.sample_record(n,block[k*11:(k+1)*11],xs,pairs)
                    samples.append(dict(phase=j,**w))
    require(whole[0]==dict(phase_count=len(phases),members=plan["total"],record_bytes=audit.ROW.size,
                           stream_sha256=entire.hexdigest()) and (OUT/"witnesses.bin").stat().st_size==plan["total"]*11,
            "whole witness digest, length, or record contract")
    require(len(low_stream)==len(low) and all(low_stream.get(r["n"])==(r["phase"],r["exact_below_five"]) for r in low)
            and len(set(r["n"] for r in low))==len(low), "exact low inventory")
    prime_table=audit.prime_table(math.isqrt(hi)) if low else None
    lows=[]
    for r in low:
        cert=audit.low_case(r["n"],r["exact_below_five"],pairs,xs,prime_table)
        dump(OUT/f"exact-{r['n']}.json",cert)
        lows.append({k:cert[k] for k in ("n","exact_distinct_prime_shifts","count_registered_triples","registered_triples")})
        print("LOW_CASE="+json.dumps(lows[-1]),flush=True)
    dump(OUT/"independent-samples.json",samples)
    report=dict(execution_commit=os.getenv("GITHUB_SHA"),input_plan=audit.blob(PLAN),
                exact_solver_source=audit.blob(HERE/"short_witness.cpp"),frozen_primality_source=audit.blob(audit.SOURCE),
                interval=[lo,hi],modulus=M,phase_count=len(phases),tested=plan["total"],cutoff=5,
                clamped_histogram=hist,exact_below_cutoff=lows,checked_prime_witness_records=checked_primes,
                stream_sha256=entire.hexdigest(),sample_count=len(samples),
                sample_min_exact=min(s["exact_distinct_prime_shifts"] for s in samples),
                sample_max_exact=max(s["exact_distinct_prime_shifts"] for s in samples),
                all_original_offset_rechecks=len(lows),terminal_bin_meaning="at least five distinct odd-prime shifts",
                global_statement_established=False)
    dump(OUT/"receipt.json",report)
    audit.emit_evidence("followup",[p for p in OUT.iterdir() if p.name!="witnesses.bin"])
    print("FINAL_RECEIPT="+json.dumps(report),flush=True)


if __name__=="__main__":
    main()
