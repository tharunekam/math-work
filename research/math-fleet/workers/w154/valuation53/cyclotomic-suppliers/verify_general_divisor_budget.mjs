/* Check the integer charge allocation on all five classical examples and the divisor count. */
"use strict";

function factor(n) {
    const factors = new Map();
    for (let p = 2n; p * p <= n; p += 1n) {
        while (n % p === 0n) {
            factors.set(p, (factors.get(p) || 0) + 1);
            n /= p;
        }
    }
    if (n > 1n) factors.set(n, 1);
    return factors;
}

function requireFact(test, message) {
    if (!test) throw new Error(message);
}

function divisorList(n) {
    const list = [1n];
    for (const [p, e] of factor(n)) {
        const old = list.slice();
        let power = 1n;
        for (let i = 1; i <= e; ++i) {
            power *= p;
            list.push(...old.map(d => d * power));
        }
    }
    return list.sort((u, v) => u < v ? -1 : u > v ? 1 : 0);
}

function checkExample(a, oddFactors) {
    const n = oddFactors.reduce((v, [p, e]) => v * BigInt(p) ** BigInt(e), 2n ** BigInt(a));
    const numerators = oddFactors.map(([p, e]) => 1n + BigInt(p) ** BigInt(e));
    const sigma = numerators.reduce((u, v) => u*v, 1n + 2n ** BigInt(a));
    requireFact(sigma === 2n*n, "unitary identity");
    let m = a;
    while (m % 2 === 0) m /= 2;
    const B = 2n ** BigInt(a/m);
    const odds = new Map(oddFactors.map(([p,e]) => [BigInt(p),e]));
    const R = [...odds.values()].reduce((acc,e) => acc + (e > 1 ? e : 0), 0);
    const assigned = new Set();
    const parts = new Map();
    for (const d of divisorList(BigInt(m))) {
        let C = B ** d + 1n;
        for (const [h, part] of parts) if (d%h === 0n) C /= part.C;
        let charge = 0;
        const pending = [];
        const marks = [];
        function supply(z) {
            for (const [p, e] of factor(z)) {
                if (p === 2n) continue;
                if (odds.get(p) > 1) {
                    charge += e;
                } else {
                    requireFact(odds.get(p) === 1 && e === 1 && !assigned.has(p), "simple supplier");
                    assigned.add(p);
                    pending.push(p);
                }
            }
        }
        supply(C);
        while (pending.length > 0) {
            const p = pending.pop();
            marks.push(p);
            supply(p + 1n);
        }
        parts.set(d, {C, charge, marks});
    }
    const total = [...parts.values()].reduce((acc,s) => acc+s.charge, 0);
    requireFact(total <= R, "charge capacity");
    if (a % 2 === 1) {
        for (const [d,s] of parts) if (d>1n) requireFact(s.charge > 0, "odd-a charged part");
        requireFact(R >= parts.size-1 + (odds.get(3n)>1 ? 1 : 0), "odd-a bound");
    }
    for (const v of parts.keys()) {
        const ideal = [...parts].filter(([d]) => v % d === 0n).map(([,part]) => part);
        if (ideal.every(part => part.charge === 0)) {
            const N = B ** v * ideal.flatMap(part => part.marks).reduce((x,p) => x*p, 1n);
            requireFact([6n,60n,87360n].includes(N), "Graham descent");
        }
    }
    return [n.toString(),a,R,total];
}

function checkIndexCounts(m) {
    const fs = [...factor(BigInt(m))];
    const sValues = new Set();
    for (const d of divisorList(BigInt(m))) {
        const ds = factor(d);
        if (ds.size % 2 === 1) {
            const radical = [...ds.keys()].reduce((v,p) => v*p, 1n);
            sValues.add(d/radical);
        }
    }
    const allS = fs.reduce((p,[,b]) => p*b, 1);
    const allPositive = fs.reduce((p,[,b]) => p*(b-1), 1);
    requireFact(sValues.size === allS - (fs.length%2===0 ? allPositive : 0), "odd-support count");
}

const examples = [
    [1,[[3,1]]], [2,[[3,1],[5,1]]], [1,[[3,2],[5,1]]],
    [6,[[3,1],[5,1],[7,1],[13,1]]],
    [18,[[3,1],[5,4],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]]
];
for (let m=1; m<=511; m+=2) checkIndexCounts(m);
for (const [a,odd] of examples) console.log(...checkExample(a,odd));
console.log("256 odd divisor lattices checked");
