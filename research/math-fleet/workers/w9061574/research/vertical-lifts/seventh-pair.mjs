import { readFileSync } from 'node:fs';

function uniformPair(L, first, extra, data) {
  function check(ok, msg) { if (!ok) throw Error(msg); }
  function mod(x, m) { return (x % m + m) % m; }
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
  function lcm(a,b) { return a/gcd(a,b)*b; }
  function inverse(x,m) {
    let a=mod(x,m), b=m, u=1n, v=0n;
    while (b) {
      const q=a/b;
      [a,b]=[b,a%b]; [u,v]=[v,u-q*v];
    }
    check(a===1n,"missing inverse");
    return mod(u,m);
  }
  function power(x,e,m) {
    let r=1n;
    for (x=mod(x,m);e;e/=2n) {
      if (e%2n) r=r*x%m;
      x=x*x%m;
    }
    return r;
  }
  function threePeriod(d) {
    let u=d-1n;
    while (u%7n===0n) u/=7n;
    check(power(3n,u,d)===1n,"invalid 7-free period for 3");
    return u;
  }
  function row(n,l,b,e,d) {
    check(d>1n && power(2n,e,d)===1n,"invalid 2-period");
    check((power(n,7n,d)*power(2n,mod(b,e),d)*power(3n,l,d)+1n)%d===0n,
      "divisibility failed at l="+l+" and d="+d);
  }
  check(L>=0n,"negative starting layer");
  const y=BigInt(data.baseRoot), H=BigInt(data.rootModulus)/6n;
  let S=BigInt(data.verticalPeriod);
  const period=716040, hit=new Uint8Array(period);
  for (const [kind,a,e,s] of extra) {
    check(Number.isSafeInteger(a) && Number.isSafeInteger(e) && e>0 && a>=0 && a<e &&
      period%e===0 && e%7!==0,"invalid extra class");
    for(let k=a;k<period;k+=e) hit[k]=1;
    const d=BigInt(s), u=threePeriod(d);
    if(kind==="old") {
      check(H%d===0n,"old divisor absent");
      row(y,50n,BigInt(a),BigInt(e),d);
      S=lcm(S,u);
    } else check(kind==="new","unknown row type");
  }
  check(hit.every(Boolean) && S>0n && S%7n!==0n,"incomplete cover or bad translation period");
  const t=7n*mod((49n-L)*inverse(7n,S),S);
  check((L+t-49n)%S===0n,"misaligned translation");
  let n=power(6n,t/7n,H)*y%H,Q=H,fresh=0;
  function prescribe(r,d) {
    n+=Q*mod((r-n)*inverse(Q,d),d); Q*=d;
  }
  prescribe(1n,6n);
  for (const [,a,e,s,v] of first) {
    const d=BigInt(s),u=BigInt(v);
    check(H%d===0n && S%u===0n && power(3n,u,d)===1n,"baseline period");
    row(n,L,BigInt(a)-t,BigInt(e),d);
  }
  for (const [kind,a,e,s] of extra) {
    const d=BigInt(s),E=BigInt(e),b=mod(BigInt(a)-t,E);
    if(kind==="new") {
      const u=lcm(E,threePeriod(d)),v=inverse(7n,u);
      const z=power(power(2n,b,d)*power(3n,L+1n,d)%d,v,d);
      prescribe(-inverse(z,d),d); fresh++;
    }
    row(n,L+1n,b,E,d);
  }
  check(n%6n===1n && [...first,...extra].every(r=>n>BigInt(r[3])) && n>H,
    "invalid root size or residue");
  return {degree:7,firstLayer:String(L),secondLayer:String(L+1n),firstClasses:first.length,
    secondClasses:extra.length,freshSecondBlocks:fresh,extraClassPeriod:period,
    translation:String(t),translationPeriod:String(S),root:String(n),modulus:String(Q)};
}

const args=process.argv.slice(2);
if (args.length>1 || args.some(x=>!/^\d+$/.test(x))) throw Error("usage: node seventh-pair.mjs [L]");
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),"utf8"));
console.log(JSON.stringify(uniformPair(args.length ? BigInt(args[0]) : 1n, read('./compact-classes.json'),
  read('./seventh-pair-classes.json'),read('./compact-parameters.json')),null,2));
