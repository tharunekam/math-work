#!/usr/bin/env node
/** Independently rebuild the conductor census and check that every pair
 * difference in each of the archived point sets is a unit. */
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";

const [archive, hintsFile, variant="original"] = process.argv.slice(2);
if (!["original", "window110"].includes(variant)) throw new Error("Unknown certificate variant");
const expected = variant === "window110" ? {lists:13,pairs:161280851} : {lists:11,pairs:82030080};
if (!archive || !hintsFile) {
    throw new Error("Usage: node verify-weight9-products.mjs ARCHIVE trial-hints.json [original|window110]");
}

function requireTrue(value, message) {
    if (!value) throw new Error(message);
}

function archived(name) {
    const data = execFileSync("unzip", ["-p", archive, name], {encoding: "utf8"});
    return JSON.parse(data);
}

function gcd(a, b) {
    while (b !== 0n) [a, b] = [b, a % b];
    return a < 0n ? -a : a;
}

function fibPair(n) {
    if (n === 0) return [0n, 1n];
    const [a,b] = fibPair(Math.floor(n/2));
    const c = a*(2n*b-a);
    const d = a*a+b*b;
    return n%2 ? [d,c+d] : [c,d];
}

function smallPrimes(limit) {
    const composite = new Uint8Array(limit+1), primes = [];
    for (let p=2; p<=limit; ++p) {
        if (composite[p]) continue;
        primes.push(p);
        for (let k=p*p; k<=limit; k+=p) composite[k]=1;
    }
    return primes;
}

function maximalConductors(weight) {
    const primes = smallPrimes(2*weight+1).filter(p=>p>2);
    const all = new Set();
    function extend(value, budget, i) {
        if (i === primes.length) {
            all.add(value);
            return;
        }
        const p = primes[i];
        for (let used=0; used<=budget; used+=(p-1)/2) {
            extend(value, budget-used, i+1);
            value *= p;
        }
    }
    extend(1, weight-1, 0);
    for (let v=1; v<=weight; ++v) extend(2**v, weight-v, 0);
    const sorted=[...all].sort((a,b)=>a-b);
    return sorted.filter(m=>!sorted.some(k=>k>m && k%m===0));
}

function factorCases(weight, hints) {
    const primes = smallPrimes(1000000);
    for (const p of hints) {
        requireTrue(p>1000000 && p<=1e12, "Extra prime outside trial range");
        requireTrue(!primes.some(q=>q*q<=p && p%q===0), "Composite extra factor");
    }
    const pool = [...primes, ...new Set(hints)].map(BigInt);
    const cases = new Map();
    let joint = 1n;
    for (const m of maximalConductors(weight)) {
        const [a,b] = fibPair(6*m);
        let rem=gcd(a,b-1n), count=0;
        for (const p of pool) {
            if (rem%p!==0n) continue;
            if (p!==2n) ++count;
            while (rem%p===0n) rem/=p;
        }
        let wildcardCount=0;
        for (let n=rem; n>1000000n; n/=1000001n) ++wildcardCount;
        cases.set(m,{rem,count,wildcardCount});
        joint = joint/gcd(joint,rem)*rem;
    }
    return {cases,joint};
}

function checkPairs(points, modulus, parity) {
    const largest = points.reduce((m,[s,t])=>Math.max(m,s,t),0);
    const f=[0n,1n];
    for (let i=2; i<=largest; ++i) f.push(f[i-1]+f[i-2]);
    const shifts=points.map(([s,t])=>{
        requireTrue(s>=2 && t>=2, "Index below 2");
        const odd=Number(f[s]%2n+f[t]%2n);
        requireTrue(odd>0 && odd%2!==parity, "Wrong Fibonacci parity");
        return f[s]+f[t]**2n;
    });
    requireTrue(new Set(shifts).size===shifts.length, "Duplicate integer shift");

    // A binary carry tree combines similarly sized factors before reduction.
    // All reductions occur in Z/modulus. One final GCD tests the full product.
    const bits=modulus.toString(2).length;
    const exponent=Math.round(Math.log2(bits/Math.max(150,largest/1.7)));
    const block=2**Math.max(4,Math.min(9,exponent));
    let slots=[], used=0, residue=1n, pairs=0;
    function flush() {
        if (!used) return;
        let product=1n;
        for (const entry of slots) if (entry!=null) product*=entry;
        residue=residue*(product%modulus)%modulus;
        slots=[];
        used=0;
    }
    for (let i=1; i<shifts.length; ++i) {
        for (let j=0; j<i; ++j) {
            let p=shifts[i]-shifts[j];
            if (p<0n) p=-p;
            let k=0;
            while (slots[k]!=null) {
                p*=slots[k];
                slots[k]=null;
                ++k;
            }
            slots[k]=p;
            ++pairs;
            if (++used===block) flush();
        }
    }
    flush();
    const divisor=gcd(modulus,residue);
    requireTrue(divisor===1n, "Nonunit pair difference");
    requireTrue(pairs===shifts.length*(shifts.length-1)/2, "Incomplete pair count");
    return {points:shifts.length, product_block:block, pairs, gcd:String(divisor),
            remainder_mod_1000000007:Number(residue%1000000007n)};
}

const manifest=archived("manifest.json");
const {cases,joint}=factorCases(9,JSON.parse(readFileSync(hintsFile,"utf8")));
requireTrue(cases.size===53 && joint.toString(2).length===116973, "Conductor census");
requireTrue(manifest.length===106, "Unexpected sector count");
const sectorKeys = new Set(), groups = new Map();
for (const r of manifest) {
    const sector=cases.get(r.M);
    requireTrue(sector && sector.count===r.primes, "Explicit prime count");
    requireTrue(r.wildcards===r.original_quota && r.wildcards===sector.wildcardCount,
                "Loose-prime quota");
    requireTrue(r.parity===0 || r.parity===1, "Invalid parity");
    sectorKeys.add(r.parity+"/"+r.M);
    const modulus=r.scope==="global" ? joint : sector.rem;
    requireTrue(r.scope==="global" || r.scope==="individual","Invalid point-set scope");
    if (groups.has(r.points)) {
        const old=groups.get(r.points);
        requireTrue(old.modulus===modulus && old.parity===r.parity,"Inconsistent archived list");
    } else {
        groups.set(r.points,{modulus,parity:r.parity});
    }
}
requireTrue(sectorKeys.size===106 && groups.size===expected.lists, "Incomplete sector or point-list coverage");
let total=0;
for (const name of [...groups.keys()].sort()) {
    const {modulus,parity}=groups.get(name);
    const receipt=checkPairs(archived(name),modulus,parity);
    total+=receipt.pairs;
    console.log(JSON.stringify({name,...receipt}));
}
requireTrue(total===expected.pairs, "Wrong global obligation count");
console.log(JSON.stringify({sectors:sectorKeys.size,lists:groups.size,pairs:total}));
