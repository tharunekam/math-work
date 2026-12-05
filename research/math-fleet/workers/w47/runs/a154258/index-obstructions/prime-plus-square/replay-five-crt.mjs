import { readFileSync } from "node:fs";
import assert from "node:assert/strict";

function replayFive(read, insist) {
  const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a; };
  const inv = (a, b) => {
    let x = 1n, y = 0n;
    while (b) {
      const q = a / b;
      [a, b] = [b, a % b];
      [x, y] = [y, x - q * y];
    }
    insist(a === 1n, "Repeated prime in CRT");
    return x;
  };
  const periods = new Map();
  function period(p) {
    if (periods.has(p)) return periods.get(p);
    let x = 0n, y = 1n, t = 0;
    do {
      [x, y] = [y, (x+y)%p];
      if (++t > 10000) throw Error("Period outside archive: " + p);
    } while (x !== 0n || y !== 1n);
    periods.set(p, t);
    return t;
  }
  function compute(cols, parity) {
    let a = BigInt(parity), m = 2n, L = 3n;
    const primes = [2n];
    for (const [label, value] of cols) {
      const p = BigInt(label), r = BigInt(value);
      a += m * (((r-a)*inv(m,p)%p+p)%p);
      m *= p;
      const t = BigInt(period(p));
      L = L / gcd(L,t) * t;
      primes.push(p);
    }
    let x = 0n, y = 1n;
    const exceptions = {};
    for (let t=0; t<Number(L); t++) {
      const z = (a-x*x%m+m)%m;
      insist(gcd(z,m)>1n, "Unit in purported covering system");
      for (const p of primes) if (z === p) (exceptions[String(p)] ??= []).push(t);
      [x,y] = [y,(x+y)%m];
    }
    insist(x===0n && y===1n,"Invalid total period");
    return {a:String(a),m:String(m),period:Number(L),exceptions};
  }
  const parse = n => JSON.parse(read(n));
  const sets = ((read)=>{const parse=(x)=>x.map(y=>y.map(String));const row=p=>JSON.parse(read("four-all-"+(p?"odd":"even")+".json")).classes.map(o=>parse(o.classes));const ev=row(0),od=row(1);for(let k=1;k<=5;k++)ev.push(...JSON.parse(read("five-prime-even-0"+k+".json")).map(x=>parse(x.classes)));for(let k=1;k<=9;k++)od.push(...read("five-prime-odd-systems-"+k+".tsv").trim().split("\n").map(l=>l.split("\t").map(x=>x.split(":"))));return [ev,od]})(read);
  const stringify = x => JSON.stringify(x);
  const std = s => s.map(pair => pair.map(String));
  const evenFiles = Array.from({length:5},(_,j)=>"five-prime-even-0"+(j+1)+".json");
  const four = [parse("four-all-even.json").classes, parse("four-all-odd.json").classes];
  for (const row of [...four[0], ...four[1], ...evenFiles.flatMap(parse)]) {
    const c = compute(std(row.classes),row.parity);
    insist(c.a===row.a && c.m===row.m && c.period===row.period && stringify(c.exceptions)===stringify(row.prime_equalities), "Published parity entry differs");
  }
  const exceptions = [], histogram = {};
  let n = 0;
  for (let i=1;i<=9;i++) {
    const systems = read("five-prime-odd-systems-"+i+".tsv").trim().split("\n");
    const crts = read("five-prime-odd-crt-"+i+".tsv").trim().split("\n");
    insist(systems.length===crts.length,"Mismatched TSV lengths");
    for(let j=0;j<systems.length;j++) {
      const cols=systems[j].split("\t").map(z=>z.split(":"));
      const c=compute(cols,1);
      insist([c.a,c.m,c.period].join("\t")===crts[j],"CRT replay failed at "+n);
      histogram[c.period]=(histogram[c.period]??0)+1;
      if(Object.keys(c.exceptions).length) exceptions.push({ordinal:n,a:c.a,m:c.m,period:c.period,possible_prime_equalities:c.exceptions,classes:cols});
      n++;
    }
  }
  const audit=parse("five-prime-final-audit.json");
  insist(stringify(exceptions)===stringify(audit.exceptions),"Exceptional primes differ");
  insist(stringify(histogram)===stringify(audit.period_histogram),"Period histogram differs");
  const label=s=>s.map(([p,r])=>p+":"+r).join(",");
const order=(a,b)=>BigInt(a[0])<BigInt(b[0])?-1:BigInt(a[0])>BigInt(b[0])?1:0;
const shift=(s,h)=>s.map(([p,r])=>[p,String((BigInt(r)+BigInt(h))%BigInt(p))]);
const sublabels=s=>{const k=1<<s.length,ls=[];for(let m=1;m<k;m++){const t=s.filter((_,i)=>(m>>i)&1);ls.push(label(t))}return ls};
function joinFamilies(A,B) {
 const result=new Map(), left=new Set(A.map(label)),right=new Set(B.map(label)),smallA=A.filter(s=>s.length<5),smallB=B.filter(s=>s.length<5);
 for(const [X,Y] of [[A,right],[B,left]])for(const s of X)if(s.length===5&&sublabels(s).some(l=>Y.has(l)))result.set(label(s),s);
 for(const s of smallA)for(const t of smallB){
  const u=new Map(s);let ok=true;for(const [p,r]of t){if(u.has(p)&&u.get(p)!==r){ok=false;break}u.set(p,r)}if(ok&&u.size<=5){const q=[...u].sort(order);result.set(label(q),q)}
 }
 const small=new Set([...result].filter(([,s])=>s.length<5).map(([k])=>k));
 return [...result.values()].filter(s=>!sublabels(s).some(l=>l!==label(s)&&small.has(l)));
}
  const joined=joinFamilies(sets[0],sets[1]);
  const expected=new Map(parse("five-odd-modulus-final.json").map(s=>[label(std(s.classes)),s]));
  insist(joined.length===expected.size && expected.size===214,"Incomplete odd-modulus projection");
  for(const cols of joined) {
    const v=expected.get(label(cols));insist(v,"Unexpected projected class");
    const even=compute(cols,0),odd=compute(cols,1),m=BigInt(even.m)/2n;
    insist(String(m)===v.m && String(BigInt(even.a)%m)===v.a && String(BigInt(odd.a)%m)===v.a && odd.period===v.period && even.period===v.period,"Projection CRT mismatch");
    insist(stringify([even.exceptions,odd.exceptions])===stringify(v.exceptions),"Projection exceptional prime mismatch");
  }
  return {covered_even:sets[0].length,covered_odd:sets[1].length,five_odd:n,exceptional_odd:exceptions.length,projection:joined.length};
}

const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
console.log(JSON.stringify(replayFive(read, assert.ok)));
