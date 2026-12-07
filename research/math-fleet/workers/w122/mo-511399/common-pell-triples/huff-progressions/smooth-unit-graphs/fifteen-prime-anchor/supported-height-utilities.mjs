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

function enumerateSupported(heights, moduli, size, accept) {
    const masks = heights.map(([height, kernel]) => moduli.map(modulus => {
        const residues = new Uint8Array(modulus);
        for (let y = 0; y < modulus; y++) residues[(kernel % modulus) * y * y % modulus] = 1;
        let mask = 0n;
        for (let c = 0; c < modulus; c++) {
            if (residues[(1 + (height % modulus) * c) % modulus]) mask |= 1n << BigInt(c);
        }
        return mask;
    }));
    const state = Array.from({length: size + 1}, () => moduli.map(m => (1n << BigInt(m)) - 1n));
    const selected = [];
    let branches = 0, failures = 0, frontier = 0;
    function recurse(first, depth) {
        for (let i = first; i <= heights.length - (size - depth); i++) {
            branches++;
            let possible = true;
            for (let j = 0; j < moduli.length; j++) {
                state[depth+1][j] = state[depth][j] & masks[i][j];
                if (state[depth+1][j] === 0n) { possible = false; break; }
            }
            if (!possible) { failures++; continue; }
            selected[depth] = i;
            if (depth+1 === size) { accept(selected, frontier++); }
            else recurse(i+1, depth+1);
        }
    }
    recurse(0, 0);
    return {branches, failures, frontier};
}
function verifyFixedField(entry, firstSieve, balancedOrbits, factor) {
    const {triple, first, nodeCap, D, answer} = entry;
    requireTrue(triple.length===3 && entry.triple.every(([h,d])=>Number.isSafeInteger(h)&&h>0&&Number.isSafeInteger(d)&&d>0),'positive field inputs');
    requireTrue(Number.isInteger(first)&&first>=0&&first<3&&[60000,100000].includes(nodeCap),'orbit choice');
    const classes = triple.map(([h,d])=>field(factor(h).reduce((a,[p,e])=>e%2?a*BigInt(p):a,1n),BigInt(d)));
    requireTrue(new Set(classes.map(String)).size===3,'distinct quadratic fields');
    const pairs=[[0,1],[0,2],[1,2]].map(([i,j])=>String(field(classes[i],classes[j])));
    equal(pairs,D,'pair radicands');
    const row={X:triple.map(a=>a[0]),ds:triple.map(a=>a[1]),D:pairs,per:[0,1,2].map(j=>j===first?0:1)};
    const actual = firstSieve(row,65000,850,nodeCap,balancedOrbits,false);
    requireTrue(actual.status==='closed','unresolved system');
    for(const key of ['status','at','L','bound','work','largest','orbits','indices','solutions']) equal(actual[key],answer[key],'Pell output '+key);
    for(const c of actual.solutions) requireTrue(exact(triple,BigInt(c)),'original equations');
}
export {requireTrue, equal, gcd, exact, enumerateSupported, splitSolutions, field, heightKernel, verifyFixedField};
