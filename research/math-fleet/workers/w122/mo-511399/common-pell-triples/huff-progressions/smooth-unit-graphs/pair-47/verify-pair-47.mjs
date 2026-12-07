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
export function verifyCertificate(certificate, firstSieve, balancedOrbits, first = 0, last = certificate.cover.length) {
    const primes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47];
    equal(certificate.primes, primes, 'fifteen-prime support');
    const expectedPartners = Array.from({length: 64}, (_, i) => i + 1)
        .filter(r => ![47,53,59,61].includes(r));
    const groups = certificate.groups;
    equal(groups.map(g => g.a === 47 ? g.b : g.a), expectedPartners, 'all coefficient pairs');
    const moduli = certificate.moduli;
    const localCache = moduli.map(() => new Map());
    const rows = [];
    let branches = 0;
    let failures = 0;
    let heightCount = 0;
    function localMask(index, d, height) {
        const modulus = BigInt(moduli[index]);
        const key = String(d % modulus) + ',' + String(BigInt(height) % modulus);
        const cached = localCache[index].get(key);
        if (cached !== undefined) return cached;
        const squares = new Set();
        for (let y = 0n; y < modulus; y++) squares.add(String(d * y * y % modulus));
        let mask = 0n;
        for (let c = 0n; c < modulus; c++) {
            if (squares.has(String((1n + BigInt(height) * c) % modulus))) mask |= 1n << c;
        }
        localCache[index].set(key, mask);
        return mask;
    }
    for (const group of groups) {
        requireTrue(Number.isInteger(group.a) && Number.isInteger(group.b) &&
                    0 < group.a && group.a < group.b && group.b <= 64 &&
                    (group.a === 47 || group.b === 47), 'coefficient range');
        requireTrue(group.g === 1, 'fixed coefficient normalization');
        heightCount += group.rows.length;
        for (let index = 0; index < group.rows.length; index++) {
            const [height, multiplier] = group.rows[index];
            requireTrue(Number.isSafeInteger(height) && height > 0 &&
                        Number.isSafeInteger(multiplier) && multiplier > 0, 'exact row range');
            requireTrue(index === 0 || group.rows[index - 1][0] < height, 'height order');
            const h = BigInt(height);
            let value = (1n + BigInt(group.a) * h) * (1n + BigInt(group.b) * h);
            let kernel = 1n;
            for (const prime of primes) {
                const p = BigInt(prime);
                let exponent = 0;
                while (value % p === 0n) {
                    value /= p;
                    exponent++;
                }
                if (exponent % 2) kernel *= p;
            }
            requireTrue(value === 1n && kernel === BigInt(multiplier), 'supported square class');
        }
        const masks = group.rows.map(([h, d]) => moduli.map((_, j) => localMask(j, BigInt(d), h)));
        const current = Array.from({length: 7}, () => moduli.map(() => (1n << 61n) - 1n));
        const chosen = [];
        function visit(low, depth) {
            for (let index = low; index <= group.rows.length - (6 - depth); index++) {
                branches++;
                let possible = true;
                for (let m = 0; m < moduli.length; m++) {
                    current[depth + 1][m] = current[depth][m] & masks[index][m];
                    if (current[depth + 1][m] === 0n) {
                        possible = false;
                        break;
                    }
                }
                if (!possible) {
                    failures++;
                    continue;
                }
                chosen[depth] = index;
                if (depth < 5) {
                    visit(index + 1, depth + 1);
                    continue;
                }
                const original = chosen.map(i => group.rows[i]);
                const scale = original.reduce((g, [h]) => Number(gcd(BigInt(g), BigInt(h))), 0);
                rows.push({
                    a: group.a,
                    b: group.b,
                    scale,
                    points: original.map(([h, d]) => [h / scale, d]),
                    indices: chosen.slice()
                });
            }
        }
        visit(0, 0);
    }
    requireTrue(heightCount === certificate.receipt.height_rows, 'complete height count');
    equal({regions: groups.length, branches, failures, frontier: rows.length},
          certificate.receipt.local, 'complete simultaneous residue traversal');
    equal(rows, certificate.rows, 'every surviving six-set');
    const assigned = new Array(rows.length).fill(-1);
    for (let index = 0; index < certificate.cover.length; index++) {
        const target = certificate.cover[index];
        requireTrue(target.triple.length === 3, 'three-height target');
        for (const rowIndex of target.rows) {
            requireTrue(Number.isInteger(rowIndex) && rowIndex >= 0 && rowIndex < rows.length &&
                        assigned[rowIndex] === -1, 'disjoint complete cover');
            requireTrue(target.triple.every(p => rows[rowIndex].points.some(
                q => p[0] === q[0] && p[1] === q[1])), 'target containment');
            assigned[rowIndex] = index;
        }
    }
    requireTrue(assigned.every(index => index >= 0), 'every six-set covered');
    equal(assigned, certificate.assignments, 'cover assignment');
    const keys = ['status', 'at', 'L', 'bound', 'work', 'largest', 'orbits', 'indices', 'solutions'];
    for (let index = first; index < last; index++) {
        const triple = certificate.cover[index].triple;
        const expected = certificate.results[index];
        requireTrue(expected.i === index && expected.status === 'closed', 'closed target');
        const classes = triple.map(([h, d]) => field(heightKernel(h), BigInt(d)));
        requireTrue(new Set(classes.map(String)).size === 3, 'three nonsplit quadratic fields');
        const fields = [[0,1],[0,2],[1,2]].map(([i, j]) => field(classes[i], classes[j]));
        equal(fields.map(String), expected.D, 'exact fields');
        requireTrue([0,1,2].includes(expected.firstIndex), 'selected field');
        const row = {
            X: triple.map(p => p[0]),
            ds: triple.map(p => p[1]),
            D: fields.map(String),
            per: fields.map((_, i) => i === expected.firstIndex ? 0 : 1)
        };
        const actual = firstSieve(row, 65000, 850, 100000, balancedOrbits, false);
        for (const key of keys) equal(actual[key], expected[key], 'complete norm receipt ' + index + ' ' + key);
    }
    const table = {first_only: 0, second_only: 0, both_duplicates: 0, empty: 0, other: 0};
    const lists = [];
    for (let index = 0; index < rows.length; index++) {
        const row = rows[index];
        const expected = certificate.results[assigned[index]];
        requireTrue(expected.status === 'closed', 'complete covering result');
        const coefficients = expected.solutions.map(BigInt).filter(
            c => exact(row.points, c) && c % BigInt(row.scale) === 0n)
            .map(c => String(c / BigInt(row.scale))).sort(
                (a, b) => BigInt(a) < BigInt(b) ? -1 : BigInt(a) > BigInt(b) ? 1 : 0);
        lists.push(coefficients);
        if (coefficients.length === 0) table.empty++;
        else if (coefficients.length === 1 && coefficients[0] === String(row.a)) table.first_only++;
        else if (coefficients.length === 1 && coefficients[0] === String(row.b)) table.second_only++;
        else if (coefficients.length === 2 && coefficients.includes(String(row.a)) &&
                 coefficients.includes(String(row.b))) table.both_duplicates++;
        else table.other++;
        for (const coefficient of coefficients) {
            requireTrue(coefficient === String(row.a) || coefficient === String(row.b), 'distinct third coefficient excluded');
            const c = BigInt(coefficient);
            for (const [height] of row.points) {
                const x = BigInt(height) * BigInt(row.scale);
                requireTrue(square((1n + BigInt(row.a) * x) * (1n + BigInt(row.b) * x) * (1n + c * x)),
                            'original product');
            }
        }
    }
    equal(lists, certificate.coefficient_lists, 'complete coefficient lists');
    equal(table, certificate.receipt.table, 'final classification counts');
    return {first, last, pairs: groups.length, heights: heightCount, sixSets: rows.length, table};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
    const certificate = JSON.parse(fs.readFileSync(new URL('./pair-47-certificate.json', import.meta.url), 'utf8'));
    const first = Number(process.argv[2] ?? 0);
    const last = Number(process.argv[3] ?? certificate.cover.length);
    console.log(JSON.stringify(verifyCertificate(certificate, productionFirstSieve, productionBalancedOrbits, first, last)));
}
