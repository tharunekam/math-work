import { readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

function completeCross(K,L,pair,params,horizontal,adjacentRows) {
  function check(ok,msg) { if (!ok) throw Error(msg); }
  function mod(x,m) { return (x%m+m)%m; }
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
  function inverse(x,m) {
    let a=mod(x,m),b=m,u=1n,v=0n;
    while(b) {const q=a/b;[a,b]=[b,a%b];[u,v]=[v,u-q*v];}
    check(a===1n,"missing inverse"); return mod(u,m);
  }
  function power(a,e,m) {
    let y=1n;
    for(a=mod(a,m);e;e/=2n){if(e%2n)y=y*a%m;a=a*a%m;}
    return y;
  }
  check(K>=0n && L>=0n && pair.firstLayer===String(L) &&
    pair.secondLayer===String(L+1n) && pair.degree===7,"incorrect adjacent pair");
  const baseQ=BigInt(pair.modulus), base=BigInt(pair.root), t=BigInt(pair.translation);
  let Q=baseQ,n=base;
  const x=K+t, B=-7n*(x-1n);
  check(3n**7n-2n===5n*19n*23n,"wrong common power");
  const period=237600,hit=new Uint8Array(period);
  let fresh=0,carried=0, kPeriod=1n, lPeriod=BigInt(params.verticalPeriod);
  function sevenFreeExponent(d) { let u=d-1n; while(u%7n===0n)u/=7n; return u; }
  for (const [,,,s] of adjacentRows) {
    const d=BigInt(s), u=sevenFreeExponent(d);
    check(power(3n,u,d)===1n,"invalid adjacent class period");
    lPeriod=lPeriod/gcd(lPeriod,u)*u;
  }
  for (const [kind,a,e,s] of horizontal) {
    check(Number.isSafeInteger(a) && Number.isSafeInteger(e) && e>0 && a>=0 &&
      a<e && period%e===0,"invalid horizontal class");
    for(let j=a;j<period;j+=e) hit[j]=1;
    const d=BigInt(s),E=BigInt(e),b=mod(BigInt(a)+B-t,E);
    check(d>1n && power(3n,E,d)===1n,"invalid exponent period");
    const coefficient=power(2n,K,d)*power(3n,b,d)%d;
    const u=sevenFreeExponent(d);
    check(power(2n,u,d)===1n,"invalid 2-period");
    kPeriod=kPeriod/gcd(kPeriod,u)*u;
    if(kind==="new") {
      const order=u/gcd(E,u)*E;
      const root=-inverse(power(coefficient,inverse(7n,order),d),d);
      n+=Q*mod((root-n)*inverse(Q,d),d);Q*=d;fresh++;
    } else {
      check(kind==="old" && [5n,19n,23n].includes(d) && baseQ%d===0n &&
        (power(BigInt(params.baseRoot),7n,d)*2n*power(3n,BigInt(a),d)+1n)%d===0n,
        "incorrect carried phase");
      carried++;
    }
    check((power(n,7n,d)*coefficient+1n)%d===0n,"horizontal divisor failed");
  }
  check(hit.every(Boolean) && n%baseQ===base && n%6n===1n && n>baseQ &&
    horizontal.every(r=>n>BigInt(r[3])),"incomplete final root");
  return {K:String(K),L:String(L),degree:7,horizontalPeriod:period,
    adjacentClasses:[pair.firstClasses,pair.secondClasses],horizontalClasses:horizontal.length,fresh,carried,
    kPeriod:String(kPeriod),lPeriod:String(lPeriod),
    root:String(n),modulus:String(Q)};
}

const args=process.argv.slice(2);
if(args.length!==0 && (args.length!==2 || args.some(x=>!/^\d+$/.test(x))))
  throw Error('usage: node orthogonal.mjs [K L]');
const [K,L]=(args.length?args:['1','1']).map(BigInt);
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
const pair=JSON.parse(execFileSync(process.execPath,[fileURLToPath(new URL('./seventh-pair.mjs',import.meta.url)),
  String(L)],{encoding:'utf8'}));
console.log(JSON.stringify(completeCross(K,L,pair,read('./compact-parameters.json'),
  read('./orthogonal-classes.json'),read('./seventh-pair-classes.json')),null,2));
