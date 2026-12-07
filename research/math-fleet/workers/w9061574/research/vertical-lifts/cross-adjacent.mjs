import { readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

function joinCrossPair(K,L,pair,cross,compact,rows,patch) {
  function check(ok,s) { if (!ok) throw Error(s); }
  function mod(x,m) { return (x%m+m)%m; }
  function inverse(a,m) {
    let b=m,u=1n,v=0n;
    for (a=mod(a,m);b;) { const q=a/b; [a,b]=[b,a%b]; [u,v]=[v,u-q*v]; }
    check(a===1n,"noncoprime moduli"); return mod(u,m);
  }
  function power(a,e,m) {
    let v=1n;
    for(a=mod(a,m);e;e/=2n){ if(e%2n) v=v*a%m; a=a*a%m; }
    return v;
  }
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
  const Q0=BigInt(compact.rootModulus);
  check(pair.firstLayer===String(L) && pair.secondLayer===String(L+1n) &&
    cross.K===String(K) && cross.L===String(L), "input layer mismatch");
  const removed=new Set(patch.removed.map(z=>z[3]));
  check(patch.removed.length===2 && patch.removed.every(r=>r[0]==="new" &&
    rows.some(old=>JSON.stringify(old)===JSON.stringify(r))),"unexpected deletions");
  const keep=rows.filter(r=>!removed.has(r[3]));
  const R=patch.removed.reduce((p,r)=>p*BigInt(r[3]),1n);
  const QA=BigInt(pair.modulus), QB=BigInt(cross.rootModulus);
  check(QA%R===0n && QB%Q0===0n && gcd(QA/R,QB)===Q0,"shared modulus mismatch");
  let Q=QA/R,n=BigInt(pair.root)%Q;
  function prescribe(a,d){ n+=Q*mod((a-n)*inverse(Q,d),d); Q*=d; }
  const nb=BigInt(cross.root);
  check(n%Q0===nb%Q0,"compact roots disagree");
  prescribe(nb,QB/Q0);
  check(n%QB===nb,"horizontal root was not retained");
  const t=BigInt(pair.translation);
  for(const [kind,a,e,s] of patch.added) {
    check(kind==="new","replacement has wrong kind");
    const d=BigInt(s),E=BigInt(e),b=mod(BigInt(a)-t,E);
    let u=d-1n;
    while(u%7n===0n)u/=7n;
    check(power(3n,u,d)===1n && power(2n,E,d)===1n,"invalid local orders");
    const z=power(2n,b,d)*power(3n,L+1n,d)%d;
    const w=u/gcd(u,E)*E;
    prescribe(-inverse(power(z,inverse(7n,w),d),d),d);
  }
  const hit=new Uint8Array(716040),all=[...keep,...patch.added];
  for(const [,a,e,s] of all) {
    const d=BigInt(s),E=BigInt(e);
    check(a>=0 && a<e && hit.length%e===0 && power(2n,E,d)===1n &&
      (power(n,7n,d)*power(2n,mod(BigInt(a)-t,E),d)*power(3n,L+1n,d)+1n)%d===0n,
      "second layer retained an invalid class");
    for(let j=a;j<hit.length;j+=e)hit[j]=1;
  }
  check(hit.every(Boolean) && n%QB===nb && n%(QA/R)===BigInt(pair.root)%(QA/R) &&
    n%6n===1n && n>QB && all.every(r=>n>BigInt(r[3])),"incomplete combined root");
  return {K:String(K),L:String(L),degree:7,secondClasses:all.length,
    horizontalClasses:42,secondPeriod:hit.length,root:String(n),modulus:String(Q)};
}

const args=process.argv.slice(2);
if(args.length!==0 && (args.length!==2 || args.some(x=>!/^\d+$/.test(x))))
  throw Error('usage: node cross-adjacent.mjs [K L]');
const [K,L]=(args.length?args:['4','1']).map(BigInt);
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
function run(p,params) {
  return JSON.parse(execFileSync(process.execPath,[fileURLToPath(new URL(p,import.meta.url)),
    ...params.map(String)],{encoding:'utf8'}));
}
const pair=run('./seventh-pair.mjs',[L]),cross=run('./cross.mjs',[K,L]).witness;
console.log(JSON.stringify(joinCrossPair(K,L,pair,cross,read('./compact-parameters.json'),
  read('./seventh-pair-classes.json'),read('./cross-adjacent-delta.json')),null,2));
