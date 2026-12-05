"use strict";

// Node.js, no dependencies. All physical minor coefficients are exact BigInts.
const degreeA = 3;
const degreeB = 5;
const dimension = degreeA + degreeB;
const total = Array(degreeA).fill(degreeB).concat(Array(degreeB).fill(degreeA));
const zero = Array(dimension).fill(0);
const add = (x, y) => x.map((v, i) => v + y[i]);
const key = x => x.join(",");
const marks = [];
for (let a = 0; a < degreeA; a++) {
    for (let b = 0; b < degreeB; b++) {
        const v = zero.slice();
        v[a] = v[degreeA + b] = 1;
        marks.push(v);
    }
}

function combinations(items, k, start = 0, chosen = []) {
    if (k === 0) return [chosen];
    const result = [];
    for (let i = start; i <= items.length - k; i++) {
        result.push(...combinations(items, k - 1, i + 1, chosen.concat([items[i]])));
    }
    return result;
}

function determinant(rows) {
    if (rows.length === 0) return 1n;
    return rows[0].reduce((value, x, j) => {
        if (x === 0n) return value;
        const sub = rows.slice(1).map(v => v.filter((_, k) => k !== j));
        return value + (j % 2 === 0 ? x : -x) * determinant(sub);
    }, 0n);
}

function cofactorTests(prefix) {
    const tests = [];
    const allRows = Array.from({length: dimension}, (_, i) => i);
    for (const selected of combinations(allRows, prefix.length + 1)) {
        const squareMinusColumn = selected.map(i => prefix.map(v => BigInt(v[i])));
        const cofactors = selected.map((_, i) => {
            const value = determinant(squareMinusColumn.filter((_, k) => k !== i));
            return (i + prefix.length) % 2 === 0 ? value : -value;
        });
        if (cofactors.some(x => x !== 0n)) tests.push([selected, cofactors]);
    }
    return tests;
}

function unit(tests, column) {
    return tests.some(([rows, factors]) => {
        const value = rows.reduce((s, r, j) => s + factors[j] * BigInt(column[r]), 0n);
        return value === 1n || value === -1n;
    });
}

function classify(shape) {
    const anchors = [];
    let nextA = 0;
    for (let b = 0; b < shape.length; b++) {
        for (let i = 0; i < shape[b]; i++) anchors.push(marks[degreeB * nextA++ + b]);
    }
    const root = anchors[0];
    const capacity = total.map((v, i) => v - root[i]);
    const within = v => v.every((x, i) => x <= capacity[i]);
    const fixedTests = [];
    for (let n = 0; n <= anchors.length; n++) {
        for (const subset of combinations(anchors, n)) {
            fixedTests.push(...cofactorTests([total].concat(subset)));
        }
    }
    const vetoCache = new Map();
    function nodeVeto(v) {
        const k = key(v);
        if (!vetoCache.has(k)) vetoCache.set(k, unit(fixedTests, v));
        return vetoCache.get(k);
    }
    const pairCache = new Map();
    const firstColumnCache = new Map();
    function pairVeto(a, b) {
        const ka = key(a);
        const k = [ka, key(b)].sort().join("|");
        if (!pairCache.has(k)) {
            if (!firstColumnCache.has(ka)) firstColumnCache.set(ka, cofactorTests([total, a]));
            pairCache.set(k, unit(firstColumnCache.get(ka), b));
        }
        return pairCache.get(k);
    }
    const states = new Map(anchors.map(v => [key(v), v]));
    const maxChildren = degreeA * shape.length - 1;
    for (;;) {
        const old = [...states.values()];
        const fresh = new Map();
        function tryChildren(children, sum, lower) {
            if (children.length > 0) {
                for (const mark of marks) {
                    const v = add(sum, mark);
                    const k = key(v);
                    if (!within(v) || states.has(k) || fresh.has(k) || nodeVeto(v)) continue;
                    if (children.some(c => pairVeto(c, v))) continue;
                    fresh.set(k, v);
                }
            }
            if (children.length === maxChildren) return;
            for (let i = lower; i < old.length; i++) {
                const child = old[i];
                const next = add(sum, child);
                if (within(next) && children.every(c => !pairVeto(c, child))) {
                    tryChildren(children.concat([child]), next, i);
                }
            }
        }
        tryChildren([], zero, 0);
        if (!fresh.size) break;
        for (const [k, v] of fresh) states.set(k, v);
    }
    const size = v => v.slice(0, degreeA).reduce((s, x) => s + x, 0);
    const largest = Math.max(...[...states.values()].map(size));
    if (states.has(key(capacity)) || largest >= size(capacity)) throw Error("unexcluded root");
    return [shape, states.size, largest];
}

function verify() {
    if (!unit(cofactorTests([total, marks[0]]), marks[1])) throw Error("missing leaf obstruction");
    return [[1], [2], [1, 1], [3], [2, 1], [1, 1, 1]].map(classify);
}

if (typeof module !== "undefined" && require.main === module) console.log(JSON.stringify(verify()));
