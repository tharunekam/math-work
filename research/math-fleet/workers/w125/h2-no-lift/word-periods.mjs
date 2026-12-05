// Node.js, no external packages. Run from any directory with the preceding factor certificates present.
import {readFileSync} from "node:fs";

// Test the word theorem without any square-class or H2 restriction.
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function primes(n) {
  const result=[];
  for (let d=2;d*d<=n;d++) if (n%d===0) {
    result.push(d); do n/=d; while(n%d===0);
  }
  if(n>1) result.push(n);
  return result;
}
function order(m) {
  if (m===1) return 1;
  let r=1;
  for(let k=1;k<=m;k++) {r=10*r%m; if(r===1) return k;}
  throw Error("nonunit modulus");
}
function exhaustive(width) {
  const Q=10**width-1, records=new Map();
  const divisors=[];
  for(let d=1;d*d<=Q;d++) if(Q%d===0) {
    divisors.push(d); if(d*d!==Q) divisors.push(Q/d);
  }
  for(const m of divisors) {
    const radical=primes(m).reduce((r,p)=>r*p,1);
    records.set(m,{lifted:order(m)!==order(radical),order:order(m)});
  }
  let inputOnlyLift=0, counterexamples=0;
  for(let value=0;value<=Q;value++) {
    let x=value, last=x%10, previous=last, edges=0, power=1;
    for(let i=1;i<width;i++){
      x=Math.floor(x/10);const next=x%10;
      edges+=power*Math.abs(previous-next);power*=10;previous=next;
    }
    edges+=power*Math.abs(last-previous);
    const d=Q/gcd(Q,value), m=Q/gcd(gcd(Q,value),edges);
    if(records.get(d).lifted) inputOnlyLift++;
    if(records.get(m).lifted || records.get(m).order!==records.get(d).order) counterexamples++;
  }
  return {width,words:Q+1,inputOnlyLift,counterexamples};
}

function gcdBig(a,b){while(b)[a,b]=[b,a%b]; return a;}
function boundedOrder(m,bound) {
  if(m===1n) return 1;
  let r=1n;
  for(let n=1;n<=bound;n++){r=10n*r%m;if(r===1n)return n;}
  throw Error("unexpected order");
}
function targetLifts(factorization) {
  const denominators=new Map();
  for(const [widthString,factors] of Object.entries(factorization)) {
    const width=Number(widthString);
    const ps=Object.keys(factors).map(BigInt);
    for(const p of ps) for(let a=2;a<=factors[String(p)];a++) {
      for(const q of [1n,...ps.filter(q=>q!==p)]) {
        const d=p**BigInt(a)*q, rad=p*q;
        if(denominators.has(String(d))) continue;
        const ord=boundedOrder(d,width);
        if(ord!==boundedOrder(rad,width)) denominators.set(String(d),ord);
      }
    }
  }
  let words=0, counterexamples=0;
  for(const [ds,w] of denominators) {
    const d=BigInt(ds), Q=10n**BigInt(w)-1n;
    const primes=Object.keys(factorization[w]).map(BigInt);
    const seen=new Set();
    for (let start of [1n,2n,3n,5n,7n,11n,17n,23n,59n,89n,197n,d/2n,d/3n,d-1n]) {
      start%=d;
      if(gcdBig(d,start)!==1n || seen.has(start)) continue;
      seen.add(start);words++;
      const input=(Q/d)*start;
      const digits=input.toString().padStart(w,"0");
      const e=BigInt(Array.from(digits,(c,i)=>Math.abs(Number(c)-Number(digits[(i+w-1)%w]))).join(""));
      const m=Q/gcdBig(gcdBig(Q,input),e);
      const rad=primes.filter(p=>m%p===0n).reduce((n,p)=>n*p,1n);
      if(boundedOrder(m,w)!==w || boundedOrder(rad,w)!==w) counterexamples++;
    }
  }
  return {distinctDenominators:denominators.size,words,counterexamples};
}


const checked=Array.from({length:7},(_,i)=>exhaustive(i+1));
const certificate=JSON.parse(readFileSync(new URL("../h2-screen/lucas100.json",import.meta.url),"utf8"));
const targeted=targetLifts(certificate.factors);
if (checked.some(row=>row.counterexamples) || targeted.counterexamples ||
    targeted.distinctDenominators!==108 || targeted.words!==1301) throw Error("unexpected word period");
console.log(JSON.stringify({checked,targeted},null,2));
