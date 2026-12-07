import fs from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {balancedOrbits} from '../../../../projective-grids/balanced-pell-orbits.mjs';
import {firstSieve} from '../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import {factor as factorHeight} from '../../../../projective-grids/complete-three-fibers.mjs';
import {genericCover} from '../../../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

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
function verifyFixedProjection(anchor, certificate, size) {
    const group=certificate.groups[size===6?'six':'five'];
    const expectedPrimes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47];
    equal(anchor.primes,expectedPrimes,'author primes');
    const heights=anchor.heights.map(([h,d])=>[h,Number(d)]);
    requireTrue(heights.length===757&&heights.every(([h,d],i)=>Number.isSafeInteger(h)&&Number.isSafeInteger(d)&&h>0&&d>0&&(i===0||heights[i-1][0]<h)),'height order and bounds');
    for(const [h,d] of heights) {
        let v=(1n+BigInt(h))*(1n+2n*BigInt(h)),kernel=1n;
        for(const p of expectedPrimes.map(BigInt)) {
            let odd=false;
            while(v%p===0n) { v/=p;odd=!odd; }
            if(odd)kernel*=p;
        }
        requireTrue(v===1n&&kernel===BigInt(d),'height support and square class');
    }
    const frequencies={},positive=new Map();
    const counts=enumerateSupported(heights,anchor.sieve.moduli,size,(ids,ordinal)=>{
        const g=ids.map(i=>heights[i][0]).reduce(gcd);
        const t=ids.map(i=>[heights[i][0]/g,heights[i][1]]);
        const code=group.assignment[ordinal];requireTrue(Number.isInteger(code),'cover entry');
        let candidates;
        if(code>=0) {
            const item=certificate.fields[code];
            requireTrue(item.triple.length===3 && new Set(item.triple.map(r=>r[0])).size===3,'distinct field anchors');
            for(const [h,d] of item.triple)requireTrue(t.some(([a,b])=>a===h&&b===d),'field containment');
            candidates=item.answer.solutions;
        } else {
            const s=group.split[-code-1];
            requireTrue(s.row===ordinal&&s.pair.length===2&&s.pair[0]!==s.pair[1],'split index');
            const [a,b]=s.pair.map(i=>t[i]);
            requireTrue(field(heightKernel(a[0]), BigInt(a[1]))===field(heightKernel(b[0]),BigInt(b[1])),'split radicand');
            const actual=splitSolutions(t,s.pair);
            equal(actual,{divisors:s.divisors,solutions:s.solutions},'split factor enumeration');
            candidates=actual.solutions;
        }
        const coefficients=candidates.map(BigInt).filter(c=>c>0n&&c%BigInt(g)===0n&&exact(t,c)).map(c=>c/BigInt(g));
        coefficients.sort((a,b)=>a<b?-1:a>b?1:0);
        const label=coefficients.join(',');
        frequencies[label]=(frequencies[label]||0)+1;
        for(const c of coefficients.filter(c=>c>2n)) {
            const key=String(c);
            if(!positive.has(key))positive.set(key,new Set());
            for(const i of ids)positive.get(key).add(heights[i][0]);
        }
    });
    equal(counts,group.counts,'complete modular frontier');
    requireTrue(group.assignment.length===counts.frontier,'complete assignment');
    const models=Object.fromEntries([...positive].map(([c,rows])=>[c,[...rows].sort((a,b)=>a-b)]));
    const projection={decided:counts.frontier,frequencies,positive:models};
    requireTrue(projection.decided===group.projection.decided,'decided count');
    const freq=x=>Object.entries(x).sort((a,b)=>a[0].localeCompare(b[0]));
    equal(freq(frequencies),freq(group.projection.frequencies),'coefficient frequencies');
    equal(models,group.projection.positive,'positive models');
    return {size,counts,projection};
}
const localPath=name=>fileURLToPath(new URL(name,import.meta.url));
const read=name=>JSON.parse(fs.readFileSync(localPath(name),'utf8'));
const anchor=read('./fifteen-prime-anchor-certificate.json');
const certificate=read('./unanchored-five-and-six.json');
equal(certificate.source,anchor.source,'source identity');
function project() {
    const results=[6,5].map(size=>verifyFixedProjection(anchor,certificate,size));
    for(const expected of certificate.anchorWholeFibers) {
        equal(genericCover(expected.abc),expected,'unrestricted original fiber '+expected.abc.join(','));
    }
    console.log(JSON.stringify({results,ordinaryModels:certificate.anchorWholeFibers.map(r=>({abc:r.abc,marks:r.marks}))}));
}
const mode=process.argv[2]??'--all';
if(mode==='--projection') {
    project();
} else if(mode==='--fields') {
    const from=Number(process.argv[3]),to=Number(process.argv[4]);
    requireTrue(Number.isInteger(from)&&Number.isInteger(to)&&from>=0&&to>=from&&to<=certificate.fields.length,'field interval');
    for(let i=from;i<to;i++) verifyFixedField(certificate.fields[i],firstSieve,balancedOrbits,factorHeight);
} else if(mode==='--all') {
    for(let from=0;from<certificate.fields.length;from+=25) {
        const to=Math.min(from+25,certificate.fields.length);
        const command=spawnSync(process.execPath,['--max-old-space-size=192',fileURLToPath(import.meta.url),'--fields',String(from),String(to)],{stdio:'inherit'});
        if(command.error)throw command.error;
        requireTrue(command.status===0,'field range '+from+' to '+to);
    }
    project();
} else throw Error('use --all, --projection, or --fields FIRST LAST');
