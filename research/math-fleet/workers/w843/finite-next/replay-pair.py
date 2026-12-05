"""Independent integer replay of a weighted no-cover tree and an explicit CRT unit gap."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import gcd, prod
from pathlib import Path
import sys


def check(certificate, witness):
    raw = certificate.read_bytes()
    data, lower = json.loads(raw), json.loads(witness.read_bytes())
    cutoff, length = data["cutoff"], data["length"]
    primes = [p for p in range(2,cutoff+1) if all(p%d for d in range(2,p))]
    if lower["primes"] != primes or lower["cutoff"] != cutoff or lower["length"] != length-1:
        raise ValueError("inconsistent target")
    counts = {"splits":0,"leaves":0,"arms":0,"total_mass":0,"least_margin":None,
              "max_weight":0,"deepest_split":0}
    def branch(node,fixed):
        if "prime" in node:
            p=node["prime"]
            if p not in primes or p in fixed or len(node["children"])!=p:
                raise ValueError("invalid residue split")
            counts["splits"]+=1
            counts["arms"]+=p
            for r,child in enumerate(node["children"]):
                branch(child,fixed|{p:r})
            return
        samples=node["sites"]
        if node.get("type")!="weights" or not samples or len(set(n for n,_ in samples))!=len(samples):
            raise ValueError("invalid weighted support")
        for n,w in samples:
            if type(n) is not int or type(w) is not int or not 1<=n<=length or w<=0:
                raise ValueError("invalid positive integer sample")
            if any(n%p==r for p,r in fixed.items()):
                raise ValueError("sample belongs to an already selected residue")
        capacity=0
        for p in primes:
            if p in fixed:
                continue
            mass=Counter()
            for n,w in samples:
                mass[n%p]+=w
            capacity+=max(mass.values())
        total=sum(w for _,w in samples)
        margin=total-capacity
        if margin<=0:
            raise ValueError("nonpositive strict dual margin")
        counts["leaves"]+=1
        counts["total_mass"]+=total
        counts["least_margin"]=min(counts["least_margin"] or margin,margin)
        counts["max_weight"]=max(counts["max_weight"],max(w for _,w in samples))
        counts["deepest_split"]=max(counts["deepest_split"],len(fixed)-3)
    profiles=[tuple(row["profile"]) for row in data["profiles"]]
    if length%2 or len(profiles)!=15 or set(profiles)!=set(product([0],range(3),range(5))):
        raise ValueError("missing parity-normalized profile")
    for row in data["profiles"]:
        branch(row["tree"],dict(zip(primes,row["profile"])))
    for n in range(1,length+1):
        if (length+1-n)%2 == n%2:
            raise ValueError("parity reflection failed")
    residues=lower["residues"]
    if len(residues)!=len(primes) or any(type(r) is not int or r<0 or r>=p for p,r in zip(primes,residues)):
        raise ValueError("invalid lower residue vector")
    period=prod(primes)
    origin=sum(-r*(period//p)*pow(period//p,-1,p) for p,r in zip(primes,residues))%period
    if gcd(origin,period)!=1 or gcd(origin+length,period)!=1:
        raise ValueError("CRT endpoints are not units")
    for n in range(1,length):
        if gcd(origin+n,period)==1 or not any(n%p==r for p,r in zip(primes,residues)):
            raise ValueError("covering has a hole")
    old=[n for n in range(1,length) if all(n%p!=r for p,r in zip(primes[:-1],residues[:-1]))]
    return {"cutoff":cutoff,"Y":length-1,"uncoverable_length":length,
            "primes":primes,"residues":residues,"primorial":period,
            "consecutive_units":[origin,origin+length],"old_survivors":old,
            "proof":counts,"certificate_sha256":sha256(raw).hexdigest()}


if __name__=="__main__":
    print(json.dumps(check(*[Path(p) for p in sys.argv[1:]]),indent=2))
