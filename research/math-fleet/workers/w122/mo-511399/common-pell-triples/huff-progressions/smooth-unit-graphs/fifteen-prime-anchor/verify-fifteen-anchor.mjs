import fs from 'node:fs';
import {pathToFileURL} from 'node:url';
import {firstSieve as productionFirstSieve} from '../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits as productionBalancedOrbits} from '../../../../projective-grids/balanced-pell-orbits.mjs';

function requireTrue(condition, message) {
    if (!condition) throw new Error(message);
}
function equal(actual, expected, message) {
    requireTrue(JSON.stringify(actual) === JSON.stringify(expected), message);
}
function gcd(a, b) {
    while (b) [a, b] = [b, a % b];
    return a;
}
function integerRoot(value) {
    if (value < 2n) return value;
    let root = 1n << BigInt(Math.ceil(value.toString(2).length / 2));
    for (;;) {
        const next = (root + value / root) / 2n;
        if (next >= root) return root;
        root = next;
    }
}
function square(value) {
    if (value < 0n) return false;
    const root = integerRoot(value);
    return root * root === value;
}
function factor(value) {
    const factors = [];
    for (let p = 2n; p * p <= value; p += p === 2n ? 1n : 2n) {
        if (value % p) continue;
        let exponent = 0;
        do {
            value /= p;
            exponent++;
        } while (value % p === 0n);
        factors.push([p, exponent]);
    }
    if (value > 1n) factors.push([value, 1]);
    return factors;
}
function heightKernel(value) {
    return factor(BigInt(value)).reduce((result, [p, e]) => e % 2 ? result * p : result, 1n);
}
function field(a, b) {
    const common = gcd(a, b);
    return (a / common) * (b / common);
}
function exact(triple, coefficient) {
    return triple.every(([height, multiplier]) => {
        const value = 1n + BigInt(height) * coefficient;
        const d = BigInt(multiplier);
        return value % d === 0n && square(value / d);
    });
}
function splitSolutions(triple, pair) {
    const a = BigInt(triple[pair[0]][0]);
    const b = BigInt(triple[pair[1]][0]);
    const gap = b > a ? b - a : a - b;
    let divisors = [1n];
    for (const [p, e] of factor(gap)) {
        const old = divisors.slice();
        let power = 1n;
        for (let j = 1; j <= 2 * e; j++) {
            power *= p;
            for (const d of old) divisors.push(d * power);
        }
    }
    const norm = gap * gap;
    const solutions = new Set();
    for (const r of divisors) {
        const s = norm / r;
        if (r > s || (r + s) % 2n) continue;
        const numerator = r + s - 2n * a - 2n * b;
        const denominator = 4n * a * b;
        if (numerator <= 0n || numerator % denominator) continue;
        const coefficient = numerator / denominator;
        if (exact(triple, coefficient)) solutions.add(String(coefficient));
    }
    return {divisors: divisors.length, solutions: [...solutions]};
}

export function verifyCertificate(certificate, firstSieve, balancedOrbits, first = 0, last = certificate.targets.length) {
    equal(certificate.primes, [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47], 'the fifteen primes');
    const heights = certificate.heights.map(([h, d]) => [h, BigInt(d)]);
    requireTrue(heights.every(([, d]) => d > 0n && d <= BigInt(Number.MAX_SAFE_INTEGER)), 'exact multiplier range');
    requireTrue(heights.length === 757, 'complete height count');
    requireTrue(heights.every(([h]) => Number.isSafeInteger(h) && h > 0), 'height integers');
    requireTrue(heights.every(([h], i) => i === 0 || heights[i - 1][0] < h), 'height ordering');
    equal(heights[0].map(String), ['1', '6'], 'anchor');
    for (const [h, d] of heights) {
        let value = (1n + BigInt(h)) * (1n + 2n * BigInt(h));
        let expected = 1n;
        for (const prime of certificate.primes) {
            const p = BigInt(prime);
            let exponent = 0;
            while (value % p === 0n) {
                value /= p;
                exponent++;
            }
            if (exponent % 2) expected *= p;
        }
        requireTrue(value === 1n && expected === d, 'supported height multiplier');
    }
    const moduli = certificate.sieve.moduli;
    const masks = heights.map(([h, d]) => moduli.map(modulus => {
        const m = BigInt(modulus);
        const values = new Set();
        for (let z = 0n; z < m; z++) values.add(String(d * z * z % m));
        let mask = 0n;
        for (let c = 0n; c < m; c++) {
            if (values.has(String((1n + BigInt(h) * c) % m))) mask |= 1n << c;
        }
        return mask;
    }));
    const targets = [];
    const failures = moduli.map(() => 0);
    let pairs = 0;
    for (let i = 1; i < heights.length; i++) {
        for (let j = i + 1; j < heights.length; j++) {
            pairs++;
            let failed = -1;
            for (let m = 0; m < moduli.length; m++) {
                if ((masks[0][m] & masks[i][m] & masks[j][m]) === 0n) {
                    failed = m;
                    break;
                }
            }
            if (failed >= 0) {
                failures[failed]++;
            } else {
                targets.push({triple: [0, i, j].map(k => [heights[k][0], Number(heights[k][1])]), indices: [0, i, j]});
            }
        }
    }
    requireTrue(pairs === certificate.sieve.pairs, 'pair count');
    equal(failures, certificate.sieve.failures, 'modular exclusions');
    equal(targets, certificate.targets, 'complete surviving triples');
    const keys = ['status', 'at', 'L', 'bound', 'work', 'largest', 'orbits', 'indices', 'solutions'];
    for (let index = first; index < last; index++) {
        const triple = targets[index].triple;
        const expected = certificate.results[index];
        requireTrue(expected.i === index && expected.status === 'closed', 'closed indexed target');
        const classes = triple.map(([h, d]) => field(heightKernel(h), BigInt(d)));
        if (expected.method === 'split-norm') {
            const [i, j] = expected.pair;
            requireTrue([0,1,2].includes(i) && [0,1,2].includes(j) && i !== j, 'distinct split pair');
            requireTrue(classes[i] === classes[j], 'split field');
            const actual = splitSolutions(triple, expected.pair);
            requireTrue(actual.divisors === expected.divisors, 'split divisor count');
            equal(actual.solutions, expected.solutions, 'split solutions');
        } else {
            requireTrue(new Set(classes.map(String)).size === 3, 'three nonsplit fields');
            const fields = [[0, 1], [0, 2], [1, 2]].map(([i, j]) => field(classes[i], classes[j]));
            equal(fields.map(String), expected.D, 'exact pair fields');
            requireTrue([0, 1, 2].includes(expected.firstIndex), 'selected field');
            const row = {
                X: triple.map(p => p[0]),
                ds: triple.map(p => p[1]),
                D: fields.map(String),
                per: fields.map((_, i) => i === expected.firstIndex ? 0 : 1)
            };
            const actual = firstSieve(row, 65000, 850, 100000, balancedOrbits, false);
            for (const key of keys) equal(actual[key], expected[key], 'Pell replay ' + index + ' ' + key);
        }
        for (const value of expected.solutions) requireTrue(exact(triple, BigInt(value)), 'original three equations');
    }
    const coefficients = [...new Set(certificate.results.flatMap(r => r.solutions))]
        .map(BigInt).filter(c => c > 2n).sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
    const models = coefficients.map(c => ({
        abc: ['1', '2', String(c)],
        marks: heights.filter(([h, d]) => exact([[h, d]], c)).map(([h]) => String(h))
    }));
    equal(models, certificate.models, 'complete projected models');
    return {first, last, pairs, survivingTriples: targets.length, models};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
    const certificate = JSON.parse(fs.readFileSync(new URL('./fifteen-prime-anchor-certificate.json', import.meta.url), 'utf8'));
    const first = Number(process.argv[2] ?? 0);
    const last = Number(process.argv[3] ?? certificate.targets.length);
    console.log(JSON.stringify(verifyCertificate(certificate, productionFirstSieve, productionBalancedOrbits, first, last)));
}
