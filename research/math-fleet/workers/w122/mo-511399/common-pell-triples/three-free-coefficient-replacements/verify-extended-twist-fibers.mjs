import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import {sources} from './verify.mjs';

function gcd(a,b){while(b!==0n){[a,b]=[b,a%b];}return a;}
function primeFactors(value) {
  let v=BigInt(value);const primes=[];
  for(let p=2n;p*p<=v;p+=p===2n?1n:2n) {
    if(v%p!==0n)continue;
    primes.push(p);do{v/=p;}while(v%p===0n);
  }
  if(v>1n)primes.push(v);
  return primes;
}
function shape(abc) {
  const [a,b,c]=abc.map(BigInt);
  let p=c*(b-a),q=b*(c-a);const g=gcd(p,q);p/=g;q/=g;
  if(2n*p>q)p=q-p;
  return [p,q];
}
function dedupShapes(seeds) {
  const rows=new Map();
  for(const seed of seeds){const key=shape(seed).join('/');if(!rows.has(key))rows.set(key,seed);}
  return [...rows.values()];
}
function allCharts(seeds,lower,upper) {
  const output=new Set();
  for(const seed of seeds) {
    const [a,b,c]=seed.map(BigInt),[t,q]=shape(seed);
    const basePrimes=new Set([a,b,c,b-a,c-b,c-a].flatMap(primeFactors));
    for(const p of new Set([t,q-t]))for(let first=lower;first<=upper;first++) {
      const A=BigInt(first),k=q-p,num=p*q*A*A;
      let n=num,divisors=[1n];
      for(const l of new Set([...basePrimes,...primeFactors(A)])) {
        const old=[...divisors];let pow=1n;
        while(n%l===0n){n/=l;pow*=l;for(const oldD of old){const v=oldD*pow;if(v<p*A)divisors.push(v);}}
      }
      assert.equal(n,1n);
      for(const d of divisors) {
        if(d>=p*A)continue;
        const e=num/d;
        if((q*A-d)%k!==0n||(e-p*A)%k!==0n)continue;
        const B=(q*A-d)/k,C=(e-p*A)/k;
        if(!(A<B&&B<C&&gcd(gcd(A,B),C)===1n))continue;
        assert.equal(q*C*(B-A),p*B*(C-A));
        output.add([A,B,C].join('/'));
      }
    }
  }
  return output;
}
function checkSet(records,scope,solve) {
  const hist={},seen=new Set();let classes=0,marks=0;
  for(const row of records) {
    const key=row.abc.join('/');assert(scope.has(key)&&!seen.has(key));seen.add(key);
    assert.deepEqual(solve(row.abc),row);
    for(const [x,y] of row.marks) {
      const X=BigInt(x),Y=BigInt(y);assert(X>0n&&Y>0n&&Y**2n===row.abc.reduce((prod,a)=>prod*(1n+BigInt(a)*X),1n));
    }
    hist[row.marks.length]=(hist[row.marks.length]||0)+1;classes+=row.classes.length;marks+=row.marks.length;
  }
  assert.equal(seen.size,scope.size);
  return {models:seen.size,classes,marks,hist};
}
function verify(modelData,groups,solve=genericCover){
  const abc=modelData.records.map(row=>row.abc),rich=dedupShapes(abc),existing=new Set(abc.map(a=>a.join('/')));
  assert.equal(rich.length,409);assert.equal(sources.length,12);
  const primitive=new Set(abc.map(triple=>{const [a,b,c]=triple.map(BigInt),g=gcd(gcd(a,b),c);return [a/g,b/g,c/g].join('/');}).filter(k=>!existing.has(k)));
  const scopes=[allCharts(sources.map(r=>r.abc),65,256),allCharts(rich,1,16),primitive,allCharts(rich,17,32)];
  return scopes.map((scope,i)=>checkSet(groups[i],scope,solve));
}
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const primary=read('./two-anchor-complete-fibers.json');
const groups=['./five-shapes-65-256.json','./two-anchor-shapes-1-16.json','./two-anchor-additional-primitive.json','./two-anchor-shapes-17-32.json'].map(read);
console.log(JSON.stringify(verify(primary,groups)));
