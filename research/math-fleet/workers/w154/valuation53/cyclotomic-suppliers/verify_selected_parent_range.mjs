/* Independent finite replay for the forced Mersenne/Cunningham forest.
   Run with Node.js 18 or later. Standard library only. */
"use strict";

const S = 42133553;
const forms = [[2,1],[4,3],[8,1],[16,3],[32,7],[64,15],[128,31]];

function check(condition, description) {
    if (!condition) throw new Error(description);
}

function oddSieve(limit) {
    const composite = new Uint8Array(Math.floor(limit / 2) + 1);
    composite[0] = 1;
    for (let p = 3; p*p <= limit; p += 2) {
        if (composite[p >> 1]) continue;
        for (let n = p*p; n <= limit; n += 2*p) composite[n >> 1] = 1;
    }
    return composite;
}

const composite = oddSieve(2*S+27);
function isPrime(n) {
    check(n >= 0 && n <= 2*S+27, "sieve bounds");
    return n === 2 || (n % 2 === 1 && !composite[n >> 1]);
}
function primeList(limit) {
    const ps = [];
    for (let p = 3; p <= limit; p += 2) if (isPrime(p)) ps.push(p);
    return ps;
}

// All number products occur below 2^53; 4,000,000 is the largest modulus here.
function pow4Small(n, p) {
    check(p <= 4000000 && n >= 0 && Number.isSafeInteger(n), "arithmetic bounds");
    let v = 1, a = 4;
    while (n > 0) {
        if (n % 2) v = v*a % p;
        a = a*a % p;
        n = Math.floor(n/2);
    }
    return v;
}
function powBig(a, n, p) {
    let v = 1n;
    while (n > 0n) {
        if (n % 2n) v = v*a % p;
        a = a*a % p;
        n /= 2n;
    }
    return v;
}

function simpleFactor(q, ps) {
    for (const p of ps) {
        const x = pow4Small(q,p);
        for (const [a,b] of forms) if ((a*x-b) % p === 0) return p;
    }
    return null;
}

function pathBound(q, depth, ps, residues) {
    // Exact integral units: multiply (X-1) times each reciprocal by 2^depth.
    const candidates = new Map();
    const bounds = new Map();
    function allowed(d, b) {
        const key = d + "/" + b;
        if (!candidates.has(key)) {
            const a = 2**d;
            let possible = true;
            for (let i = 0; i < ps.length; ++i) {
                if (((a % ps[i])*residues[i]-b) % ps[i] === 0) {
                    possible = false;
                    break;
                }
            }
            candidates.set(key,possible);
        }
        return candidates.get(key);
    }
    function visit(d, b) {
        const key = d + "/" + b;
        if (bounds.has(key)) return bounds.get(key);
        let parentBound = 1; // whole predecessor chain starting past depth
        for (let k = 1; d+k <= depth; k += 2) {
            const nextB = 2**k*b+1;
            if (allowed(d+k,nextB)) {
                parentBound = Math.max(parentBound,visit(d+k,nextB));
            }
        }
        const result = 2**(depth-d) + parentBound;
        bounds.set(key,result);
        return result;
    }
    let sum = 0;
    for (let d = 1; d <= depth; d += 2) {
        if (isPrime(2*q+d) && allowed(d,1)) sum += visit(d,1);
    }
    // Odd exponents d>=depth+2 have combined scaled tail <=2/3.
    return { upper:3*sum+2, unit:3*2**depth };
}

function excludedByPaths(q, ps) {
    const residues = Uint32Array.from(ps, p => pow4Small(q,p));
    for (const depth of [9,13]) {
        const b = pathBound(q,depth,ps,residues);
        if (b.upper < b.unit) {
            // X=4^q >= 4^29 > 3*unit makes the exact product gap exceed this upper bound.
            check(4n**29n > 3n*BigInt(b.unit), "strict gap comparison");
            return [depth,b.upper,b.unit];
        }
    }
    return null;
}

function checkPrimeBases() {
    let qCount = 0, uCount = 0, twinCount = 0;
    const small = primeList(65535);
    const survivors = [];
    for (let q = 29; q < S; q += 30) {
        if (!isPrime(q)) continue;
        ++qCount;
        if (!isPrime(2*q+1)) continue;
        ++uCount;
        if (!isPrime(2*q+3)) continue;
        ++twinCount;
        if (!simpleFactor(q,small)) survivors.push(q);
    }
    check(qCount===319527 && uCount===65813 && twinCount===12590, "prime-base checkpoints");
    check(survivors.length===46, "small-factor checkpoint");
    let first = 0, second = 0;
    const extra = primeList(4000000);
    const last = [];
    for (const q of survivors) {
        if (excludedByPaths(q,small)) ++first;
        else if (excludedByPaths(q,extra)) ++second;
        else last.push(q);
    }
    check(first===33 && second===10 && last.join(",")==="882449,1975049,22766129", "path checkpoints");
    check(powBig(2n,2n*882449n+3n,84715249n)===1n, "terminal divisor for 882449");
    check(powBig(2n,2n*1975049n+1n,7900199n)===1n, "terminal divisor for 1975049");
    check((32n*powBig(4n,22766129n,25875671n)-7n) % 25875671n===0n, "supplier divisor for 22766129");
    console.log("prime bases",qCount,"u prime",uCount,"both prime",twinCount,
                "after first filters",survivors.length,"path exclusions",first,second,"explicit",last.length);
}

function checkPowers() {
    // For k>=3, q^(k+1)<S^2 implies q<sqrt(S). Conversely s=q^k<S always implies q^(k+1)<S^2.
    const small = primeList(4493), threshold = BigInt(S), limit = threshold*threshold;
    let low = 0, high = 0, maxFactor = 0;
    for (let q = 29; q*q < S; q += 30) {
        if (!isPrime(q)) continue;
        const Q = BigInt(q);
        for (let k = 3; Q**BigInt(k+1) < limit; k += 2) {
            const s = Q**BigInt(k);
            let factor = null;
            for (const p of small) {
                const P = BigInt(p);
                const X = powBig(4n,s,P);
                if ((2n*s+1n)%P === 0n || (2n*s+3n)%P === 0n ||
                    forms.some(([a,b]) => (BigInt(a)*X-BigInt(b))%P === 0n)) {
                    factor = p;
                    break;
                }
            }
            check(factor !== null && BigInt(factor)<2n*s+1n,"missing proper factor at "+q+","+k);
            maxFactor = Math.max(maxFactor,factor);
            if (s<threshold) ++low;
            else ++high;
        }
    }
    check(low===8 && high===107 && maxFactor===4493,"prime-power checkpoints");
    console.log("odd powers below s threshold",low,"above it but q*s<S^2",high,"largest required divisor",maxFactor);
}

checkPrimeBases();
checkPowers();
