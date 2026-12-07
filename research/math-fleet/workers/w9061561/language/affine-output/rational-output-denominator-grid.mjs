// node rational-output-denominator-grid.mjs
import { pathToFileURL } from "node:url";

export const scale = 1000000;
export function gcd(a,b) {
  while(b) [a,b]=[b,a%b];
  return a;
}
function factors(n) {
  const primes=[];
  for(let p=2;p*p<=n;p++) if(n%p===0) {
    primes.push(p);
    while(n%p===0) n/=p;
  }
  if(n>1) primes.push(n);
  return primes;
}
function valuation(n,p) {
  let exponent=0;
  while(n%p===0) { n/=p; exponent++; }
  return exponent;
}
function lcm(a,b) { return a/gcd(a,b)*b; }
function order(p) {
  let r=10%p, d=1;
  while(r!==1) { r=10*r%p; d++; }
  return d;
}
// The fixed width is significant: any initial zeros in this six-digit
// substring are ordinary difference-zero steps.
const previous=new Uint16Array(scale/10);
for(let n=0;n<previous.length;n++) {
  let digits=String(n).padStart(5,"0"), mask=1023;
  for(const ch of digits) {
    const d=Number(ch);
    mask=(mask<<d|mask>>d)&1023;
  }
  previous[n]=mask;
}
export const forbidden=[];
for(let n=0;n<scale;n++) {
  const mask=previous[Math.floor(n/10)], d=n%10;
  if(!((mask<<d|mask>>d)&1023)) forbidden.push(n);
}
function uncoveredCell(m) {
  const events=new Int32Array(scale+1);
  for(const h of forbidden) {
    const lo=m*h%scale, hi=lo+m;
    if(hi<=scale) { events[lo]++; events[hi]--; }
    else { events[lo]++; events[scale]--; events[0]++; events[hi-scale]--; }
  }
  let active=0;
  for(let i=0;i<scale;i++) {
    active+=events[i];
    if(active===0) return i;
  }
  return null;
}
export function candidateDenominators(m, allow487 = false) {
  // Assume the prime divisors of q include no base-ten Wieferich prime
  // other than three. The only extra root for the descent is then three.
  const support=new Set([3,...factors(m)]);
  if (allow487) support.add(487);
  for(const p of support) for(const l of factors(p-1)) if(l!==2&&l!==5) support.add(l);
  const majorant=[...support].reduce((d,p)=>lcm(d,p-1),1);
  let candidates=[1];
  for(const p of support) {
    const t=p===3 || (allow487 && p===487) ? 2 : 1;
    const max=Math.floor((t+valuation(majorant,p)+valuation(m,p))/2);
    const next=[];
    for(const q of candidates) for(let a=m%p===0?1:0; a<=max; a++) next.push(q*p**a);
    candidates=next;
  }
  const accepted=[];
  for(const q of candidates) {
    const primes=factors(q);
    const d=primes.reduce((n,p)=>lcm(n,order(p)),1);
    let grid=1;
    for(const p of primes) grid*=p**Math.max(0,2*valuation(q,p)-(p===3 || (allow487 && p===487) ? 2 : 1)-valuation(d,p));
    if(grid===m) accepted.push(q);
  }
  return accepted.sort((a,b)=>a-b);
}
function report() {
  const results=[];
  for(let m=1;m<250;m++) {
    if(gcd(m,10)!==1) continue;
    const offsetCell=uncoveredCell(m);
    if(offsetCell!==null) results.push({m,offsetCell,denominators:candidateDenominators(m)});
  }
  console.log(JSON.stringify({forbiddenSixDigitWords:forbidden.length,results},null,2));
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) report();
