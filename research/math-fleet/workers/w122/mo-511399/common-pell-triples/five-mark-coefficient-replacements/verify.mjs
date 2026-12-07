import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {firstSieve} from '../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../../projective-grids/balanced-pell-orbits.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import {factorEngine} from '../origin-catalog/origin-catalog.mjs';

function makeFiveTargets(seeds,engine){
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function root(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const r=(s+n/s)/2n;if(r>=s)return s;s=r;}}
function merge(a,b){const g=gcd(a,b);return a/g*(b/g);}
function ker(n){let k=1n;for(const [p,e] of engine.factor(n))if(e%2)k*=p;return k;}
const periods=new Map;
function period(d){if(periods.has(d))return periods.get(d);const s=root(d);if(s*s===d)return 0;let p=0n,q=1n,a=s;for(let i=1;i<=3500;i++){p=a*q-p;q=(d-p*p)/q;if(q===1n){periods.set(d,i);return i;}a=(s+p)/q;}periods.set(d,3501);return 3501;}
const out=[];for(const[abc,marks]of seeds){const A=abc.map(BigInt),H=marks.map(BigInt);for(const h of H){const product=A.reduce((v,a)=>v*(1n+a*h),1n);if(root(product)**2n!==product)throw Error('source');}
for(let removed=0;removed<3;removed++){const pair=A.filter((_,i)=>i!==removed);const m=H.map(h=>{const d=ker(1n+A[removed]*h);const both=(1n+pair[0]*h)*(1n+pair[1]*h);if(both%d||root(both/d)**2n!==both/d)throw Error('multiplier');return d;});
for(let i=0;i<H.length;i++)for(let j=i+1;j<H.length;j++)for(let k=j+1;k<H.length;k++){
const keep=[i,j,k],ret=keep.map(t=>H[t]),g=ret.reduce(gcd),X=ret.map(h=>h/g),ds=keep.map(t=>m[t]),names=X.map((h,i)=>merge(ker(h),ds[i])),D=[[0,1],[0,2],[1,2]].map(([i,j])=>merge(names[i],names[j])),per=D.map(period);
out.push({abc,marks,removed,keep,pair:pair.map(String),g:String(g),X:X.map(String),ds:ds.map(String),D:D.map(String),per,known:String(g*A[removed])});
}}}return out;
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


const packet=JSON.parse(readFileSync(new URL('certificates.json',import.meta.url),'utf8'));
const targets=makeFiveTargets(packet.seeds,factorEngine());
assert.deepEqual(targets,packet.rows.map(r=>r.target));
const distinct=new Map();let splitCount=0,duplicateOutcomes=0;
for(let i=0;i<targets.length;i++) {
  const target=targets[i],splitPair=target.D.indexOf('1');
  let proof;
  if(splitPair>=0) {
    splitCount++;
    const triple=target.X.map((h,i)=>[h,target.ds[i]]);
    proof={method:'split',...splitSolutions(triple,[[0,1],[0,2],[1,2]][splitPair])};
   } else {
    const row=packet.rows[i],fields={...target};
    if(row.first!==undefined) {
      assert.ok([0,1,2].includes(row.first));
      fields.per=[1,1,1];
      fields.per[row.first]=0;
    }
    const [primeCap,stageCap,nodeCap]=row.parameters??[65000,850,100000];
    proof={method:'pell',...firstSieve(fields,primeCap,stageCap,nodeCap,balancedOrbits,false)};
  }
  assert.deepEqual(proof,packet.rows[i].proof);
  assert.ok(proof.solutions.includes(target.known));
  for(const value of proof.solutions) {
    const C=BigInt(value),g=BigInt(target.g);
    if(value===target.known || C%g)continue;
    const coefficient=String(C/g);
    if(target.pair.includes(coefficient)) { duplicateOutcomes++;continue; }
    const abc=[...target.pair,coefficient].map(BigInt).sort((a,b)=>a<b?-1:1);
    const marks=target.keep.map(i=>target.marks[i]);
    distinct.set(abc.join('/'),marks);
  }
}
assert.equal(distinct.size,2);
for(const expected of packet.terminalFibers) {
  assert.ok(expected.abc.every(Number.isSafeInteger));
  const result=genericCover(expected.abc);
  assert.deepEqual(result,expected);
  assert.deepEqual(result.marks.map(([x,y])=>x),distinct.get(result.abc.join('/')));
}
console.log(JSON.stringify({systems:targets.length,splitSystems:splitCount,duplicateOutcomes,properReplacements:[...distinct],fixedFibers:packet.terminalFibers.map(row=>row.marks)}));
