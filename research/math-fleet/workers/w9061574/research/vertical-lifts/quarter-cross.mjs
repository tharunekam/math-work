import { readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

function quarterCross(K,L,auxiliary,params,original,patch,horizontal) {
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
  check(K>=0n && L>=0n && mod(K-L,4n)===3n,"K-L must equal 3 modulo 4");
  check(auxiliary.K===String(L+3n) && auxiliary.L===String(L),"wrong adjacent root");
  const discarded=new Set(patch.removed.map(r=>r[3]));
  const pair=original.filter(r=>!discarded.has(r[3])).concat(patch.added);
  let Q=BigInt(params.rootModulus);
  for (const [kind,,,s] of pair) if(kind==="new") Q*=BigInt(s);
  const baseQ=Q,base=BigInt(auxiliary.root)%Q;
  check(BigInt(auxiliary.modulus)%Q===0n,"adjacent modulus is not retained");
  let n=base;
  const P=BigInt(params.verticalPeriod), t=7n*mod((49n-L)*inverse(7n,P),P);
  const x=K+t, B=2n*x;
  check(P%4n===0n && x%4n===0n && (18n**4n-1n)%(5n*13n*17n*19n)===0n,
    "incorrect common phase");
  const period=20671200,hit=new Uint8Array(period);
  let fresh=0,carried=0;
  for (const [kind,a,e,s] of horizontal) {
    check(Number.isSafeInteger(a) && Number.isSafeInteger(e) && e>0 && a>=0 &&
      a<e && period%e===0,"invalid horizontal class");
    for(let j=a;j<period;j+=e) hit[j]=1;
    const d=BigInt(s),E=BigInt(e),b=mod(BigInt(a)+B-t,E);
    check(d>1n && power(3n,E,d)===1n,"invalid exponent period");
    const coefficient=power(2n,K,d)*power(3n,b,d)%d;
    if(kind==="new") {
      let u=d-1n;
      while(u%7n===0n)u/=7n;
      check(power(2n,u,d)===1n,"invalid 2-period");
      const order=u/gcd(E,u)*E;
      const root=-inverse(power(coefficient,inverse(7n,order),d),d);
      n+=Q*mod((root-n)*inverse(Q,d),d);Q*=d;fresh++;
    } else {
      check(kind==="old" && [5n,13n,17n,19n].includes(d) && baseQ%d===0n &&
        (power(BigInt(params.baseRoot),7n,d)*power(3n,BigInt(a),d)+1n)%d===0n,
        "incorrect carried phase");
      carried++;
    }
    check((power(n,7n,d)*coefficient+1n)%d===0n,"horizontal divisor failed");
  }
  check(hit.every(Boolean) && n%baseQ===base && n%6n===1n && n>baseQ &&
    horizontal.every(r=>n>BigInt(r[3])),"incomplete final root");
  return {K:String(K),L:String(L),degree:7,horizontalPeriod:period,
    adjacentClasses:[127,pair.length],horizontalClasses:horizontal.length,fresh,carried,
    root:String(n),modulus:String(Q)};
}

const args=process.argv.slice(2);
if(args.length!==0 && (args.length!==2 || args.some(x=>!/^\d+$/.test(x))))
  throw Error('usage: node quarter-cross.mjs [K L]');
const [K,L]=(args.length?args:['11','0']).map(BigInt);
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
const prior=JSON.parse(execFileSync(process.execPath,[fileURLToPath(new URL('./cross-adjacent.mjs',import.meta.url)),
  String(L+3n),String(L)],{encoding:'utf8'}));
console.log(JSON.stringify(quarterCross(K,L,prior,read('./compact-parameters.json'),
  read('./seventh-pair-classes.json'),read('./cross-adjacent-delta.json'),
  read('./quarter-cross-classes.json')),null,2));
