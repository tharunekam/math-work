import { readFileSync } from "node:fs";

function read(name) {
  return JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
}

function meanCoefficients(rank, group, patterns) {
  function gcd(a,b) { return b ? gcd(b,a%b) : a<0n ? -a : a; }
  function frac(a,b=1n) { const d=gcd(a,b); return [a/d,b/d]; }
  function add([a,b],[c,d]) { return frac(a*d+b*c,b*d); }
  function mul([a,b],[c,d]) { return frac(a*c,b*d); }
  function product(values) { return values.reduce((a,b)=>a*BigInt(b),1n); }
  function reciprocalSum(values) { return values.reduce((a,p)=>add(a,frac(1n,BigInt(p))),frac(0n)); }
  const D=Math.max(...patterns.map(p=>p.free)), weighted=Array.from({length:D+1},()=>frac(0n));
  for (const p of patterns) weighted[p.free]=add(weighted[p.free],frac(BigInt(p.orientations),product(p.finite)));
  const m=(group.gap-2)/2, primes=[];
  for (let n=2;n<m;n++) if (primes.every(p=>p*p>n || n%p!==0)) primes.push(n);
  const negativeDegree=frac(-BigInt(D));
  const rational=D ? add(weighted[D-1],mul(mul(negativeDegree,weighted[D]),reciprocalSum(primes))) : null;
  let leading=frac(0n), second=frac(0n);
  function visit(rows,depth,start) {
    for(let i=start;i<group.cylinders.length;i++) {
      const c=group.cylinders[i];
      if(c.fixed.some(([p,r])=>rows.has(p)&&rows.get(p)!==r)) continue;
      const u=new Map([...rows,...c.fixed]);
      const holes=c.holes.filter(t=>[...u].every(([p,r])=>(r+t)%p!==0));
      if(holes.length===rank-u.size) {
        const labels=[...u.keys()];
        const mass=frac(depth%2?-1n:1n,product(labels));
        if(holes.length===D) {
          leading=add(leading,mass);
          second=add(second,mul(mul(negativeDegree,mass),reciprocalSum(labels)));
        } else if(holes.length===D-1) second=add(second,mass);
      }
      visit(u,depth+1,i+1);
    }
  }
  visit(new Map(),0,0);
  function same(x,y) {return x[0]===y[0]&&x[1]===y[1];}
  if (!same(weighted[D],leading) || (D && !same(rational,second))) throw Error("mean coefficient disagreement");
  return {degree:D, leading:weighted[D].map(String), rationalCorrection:rational?.map(String)??null};
}

const physical = read("physical-starts.json");
const supports = read("support-patterns.json");
const expected = read("mean-coefficients.json");
for (const [rank,data] of Object.entries(physical)) {
  const result = meanCoefficients(Number(rank), data, supports[rank]);
  if (JSON.stringify(result) !== JSON.stringify(expected[rank])) throw Error("archived mean mismatch");
  console.log(JSON.stringify({rank,...result}));
}
