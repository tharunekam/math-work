import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {firstSieve} from '../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../../../../projective-grids/balanced-pell-orbits.mjs';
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
function projectSmallPairs(authorRows,pairs,primes) {
    function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
    const byDenominator=new Map();
    function add(p,q){if(q>63n)return;const a=Number(q);if(!byDenominator.has(a))byDenominator.set(a,[]);byDenominator.get(a).push(p);}
    for(const line of authorRows){const [u,v]=line.split(' ').map(BigInt);add(v,u);if(u!==v)add(u,v);}
    const out=[];
    for(const [a,b] of pairs){
        if(!Number.isSafeInteger(a)||!Number.isSafeInteger(b)||a<1||b<=a||gcd(a,b)!==1)throw Error('selected coefficient pair');
        const A=BigInt(a),B=BigInt(b),gap=b-a,seen=new Set();
        for(let q=1;q<=gap;q++)if(gap%q===0) {
            for(const p of byDenominator.get(q)||[]) {
                const top=p*BigInt(gap/q)-A;
                if(top<=0n||top%(A*B))continue;
                const H=top/(A*B);
                if(H>BigInt(Number.MAX_SAFE_INTEGER))throw Error('unsupported numeric height');
                seen.add(Number(H));
            }
        }
        const rows=[...seen].sort((x,y)=>x-y).map(h=>{
            const H=BigInt(h),one=1n+A*H,two=1n+B*H;let value=one*two,d=1n;
            for(const prime of primes){const p=BigInt(prime);let odd=false;while(value%p===0n){value/=p;odd=!odd;}if(odd)d*=p;}
            if(value!==1n||d>BigInt(Number.MAX_SAFE_INTEGER))throw Error('invalid support or unsafe multiplier');
            return [h,Number(d),one%47n===0n||two%47n===0n];
        });
        function isSquare(n) {
            if(n<2n)return true;
            let z=1n<<BigInt((n.toString(2).length+1)>>1);
            for(;;){
                const y=(z+n/z)/2n;
                if(y>=z)return z*z===n;
                z=y;
            }
        }
        const anchor=rows.findIndex(([h])=>!isSquare(1n+A*BigInt(h))&&!isSquare(1n+B*BigInt(h)));
        if(anchor<0)throw Error('missing anchor');
        out.push({a,b,rows,anchor});
    }
    return out;
}
function smallPairTargets(pools,moduli) {
    const masks=new Map(),targets=[],failures=moduli.map(()=>0);let eligible=0;
    const gcd=(a,b)=>b?gcd(b,a%b):a;
    for(const [poolIndex,pool] of pools.entries()){
        const {rows,anchor}=pool;
        const rowMasks=rows.map(([h,d])=>moduli.map((m,j)=>{
            const key=j+':'+(h%m)+','+(d%m);if(masks.has(key))return masks.get(key);
            let mask=0n;const qr=new Uint8Array(m);for(let y=0;y<m;y++)qr[(d%m)*y*y%m]=1;
            for(let c=0;c<m;c++)if(qr[(1+(h%m)*c)%m])mask|=1n<<BigInt(c);
            masks.set(key,mask);return mask;
        }));
        for(let i=0;i<rows.length;i++)if(i!==anchor)for(let j=i+1;j<rows.length;j++)if(j!==anchor&&(rows[i][2]||rows[j][2]||rows[anchor][2])){
            eligible++;let failed=false;for(let m=0;m<moduli.length;m++)if((rowMasks[anchor][m]&rowMasks[i][m]&rowMasks[j][m])===0n){failures[m]++;failed=true;break;}
            if(failed)continue;
            const indices=[anchor,i,j].sort((a,b)=>a-b),triple=indices.map(k=>rows[k].slice(0,2)),scale=triple.map(r=>r[0]).reduce(gcd);
            targets.push({poolIndex,indices,triple,scale,normalized:triple.map(([h,d])=>[h/scale,d])});
        }
    }
    return {targets,failures,eligible};
}
function verifySmallPairs(sourceText, inputs, certificate, firstSieve, balancedOrbits, factorHeight, first, last) {
    const rows=sourceText.trimEnd().split('\n');
    requireTrue(rows.length===24391&&new Set(rows).size===rows.length,'projected source row count');
    for(const line of rows) {
        const match=/^([0-9]+) ([0-9]+)$/.exec(line);
        requireTrue(Boolean(match),'projected source syntax');
        const a=BigInt(match[1]),b=BigInt(match[2]);
        requireTrue(1n<=a&&a<=63n&&a<=b&&gcd(a,b)===1n,'coprime ordered source');
        for(let v of [a,b,a+b]) {
            for(const p of inputs.primes.map(BigInt))while(v%p===0n)v/=p;
            requireTrue(v===1n,'source prime support');
        }
    }
    const pairs=[];
    for(let a=1;a<16;a++)for(let b=a+1;b<=16;b++)if(gcd(a,b)===1&&!(a===1&&b===2))pairs.push([a,b]);
    const pools=projectSmallPairs(rows,pairs,inputs.primes);
    requireTrue(pools.length===78&&pools.reduce((sum,r)=>sum+r.rows.length,0)===17405,'all height pools');
    const recomputed=smallPairTargets(pools,inputs.sieve.moduli);
    requireTrue(recomputed.eligible===1271141&&recomputed.targets.length===712,'triple census');
    equal(recomputed.failures,certificate.failures,'local exclusions');
    requireTrue(certificate.results.length===recomputed.targets.length,'coverage');
    const models=new Map();
    for(let i=0;i<recomputed.targets.length;i++) {
        const rec=recomputed.targets[i],result=certificate.results[i],tri=rec.normalized,pool=pools[rec.poolIndex];
        requireTrue(result.i===i&&result.status==='closed','closed row');
        if(first<=i&&i<last) {
            if(result.method==='split-norm') {
                const [a,b]=result.pair.map(j=>tri[j]);
                requireTrue(field(heightKernel(a[0]),BigInt(a[1]))===field(heightKernel(b[0]),BigInt(b[1])),'split field');
                const z=splitSolutions(tri,result.pair);
                equal(z,{divisors:result.divisors,solutions:result.solutions},'split solutions');
            } else {
                const answer={};for(const k of ['status','at','L','bound','work','largest','orbits','indices','solutions'])answer[k]=result[k];
                verifyFixedField({triple:tri,first:result.firstIndex,nodeCap:100000,D:result.D,answer},firstSieve,balancedOrbits,factorHeight);
            }
        }
        for(const entry of result.solutions) {
            const C=BigInt(entry),g=BigInt(rec.scale);requireTrue(exact(tri,C),'three equations');if(C%g)continue;
            const c=C/g;if(c===BigInt(pool.a)||c===BigInt(pool.b)||c<=0n)continue;
            const key=pool.a+','+pool.b+','+c;
            if(!models.has(key)) {
                requireTrue(c<=BigInt(Number.MAX_SAFE_INTEGER),'exact positive coefficient');
                const heights=pool.rows.filter(([h,d])=>exact([[h,d]],c)).map(([h])=>h);
                models.set(key,{abc:[pool.a,pool.b,Number(c)],heights});
            }
        }
    }
    const positive=[...models.values()].sort((a,b)=>a.abc[0]-b.abc[0]||a.abc[1]-b.abc[1]||a.abc[2]-b.abc[2]);
    equal(positive,certificate.positive,'positive coefficient and height lists');
    return {first,last,positive};
}

const read=name=>fs.readFileSync(fileURLToPath(new URL(name,import.meta.url)),'utf8');
const sourceText=read('./author-rows-small-summand.txt');
const sourceBlob=createHash('sha1').update('blob '+Buffer.byteLength(sourceText)+'\0').update(sourceText).digest('hex');
equal(sourceBlob,'539d350625603d7a8534904a903abac8a366059c','Git blob of the complete projected data');
const inputs=JSON.parse(read('./fifteen-prime-anchor-certificate.json'));
const certificate=JSON.parse(read('./complete-small-pairs.json'));
equal(inputs.source,certificate.source,'original source identity');
equal(inputs.sieve.moduli,certificate.moduli,'local moduli');
const first=Number(process.argv[2]??0),last=Number(process.argv[3]??certificate.results.length);
requireTrue(Number.isInteger(first)&&Number.isInteger(last)&&0<=first&&first<=last&&last<=certificate.results.length,'field interval');
const result=verifySmallPairs(sourceText,inputs,certificate,firstSieve,balancedOrbits,factorHeight,first,last);
for(const expected of certificate.whole_fibers) equal(genericCover(expected.abc),expected,'unrestricted fixed fiber');
console.log(JSON.stringify(result));
