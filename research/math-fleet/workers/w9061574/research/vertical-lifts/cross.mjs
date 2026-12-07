import { readFileSync } from 'node:fs';

function residueCover(classes) {
  function inverse(a,m) {
    let b=m, u=1, v=0;
    while (b) {
      const q=Math.floor(a/b);
      [a,b]=[b,a%b];
      [u,v]=[v,u-q*v];
    }
    if (a!==1) throw Error("branch index is not invertible");
    return ((u%m)+m)%m;
  }
  let nodes=0, depth=0;
  function cover(rows,level=0) {
    nodes++; depth=Math.max(depth,level);
    if (rows.some(([,e])=>e===1)) return true;
    if (!rows.length) return false;
    const candidates=[2,3,5,7,11,13,17,19];
    const weights=candidates.map(q=>rows.reduce((s,[,e])=>s+(e%q===0?1/e:0),0));
    const high=Math.max(...weights);
    if (!(high>0)) throw Error("no branch divisor");
    const q=candidates[weights.indexOf(high)];
    for (let j=0;j<q;j++) {
      const next=[];
      for (const [a,e] of rows) {
        if (e%q===0) {
          if (a%q===j) next.push([(a-j)/q,e/q]);
        } else {
          const r=((a-j)*inverse(q,e))%e;
          next.push([(r+e)%e,e]);
        }
      }
      if (!cover(next,level+1)) return false;
    }
    return true;
  }


  if (!cover(classes.map(r=>[r[1],r[2]]))) throw Error("uncovered exponent");
  return {nodes,depth};
}


function cross(K,L,horizontal,vertical,params) {
  function check(x,msg) { if (!x) throw Error(msg); }
  function mod(x,n) { return (x%n+n)%n; }
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
  function lcm(a,b) { return a/gcd(a,b)*b; }
  function inv(a,n) {
    let b=n,u=1n,v=0n;
    while (b) { const q=a/b; [a,b]=[b,a%b]; [u,v]=[v,u-q*v]; }
    check(a===1n,"noninvertible residue"); return mod(u,n);
  }
  function pow(a,e,n) {
    let r=1n;
    for (a=mod(a,n);e;e/=2n) { if(e%2n)r=r*a%n; a=a*a%n; }
    return r;
  }
  const difference=mod(K-L,12n);
  check(K>=0n && L>=0n && [3n,7n].includes(difference),"unsupported pair");
  const P=BigInt(params.verticalPeriod), oldQ=BigInt(params.rootModulus), H=oldQ/6n;
  const y=BigInt(params.baseRoot);
  check(P%12n===0n && gcd(P,7n)===1n,"invalid shared period");
  const t=7n*mod((49n-L)*inv(7n,P),P);
  let n=pow(6n,t/7n,H)*y%H,Q=H;
  function prescribe(a,d) {
    n+=Q*(mod(a-n,d)*inv(Q%d,d)%d);
    Q*=d;
  }
  prescribe(1n,6n);
  const reflected=difference===7n, normalizedK=reflected?8n:4n;
  check(mod(K+t,12n)===normalizedK,"normalization mismatch");
  const prepared=[];
  for (const [kind,a,e,s] of horizontal) {
    const d=BigInt(s),E=BigInt(e),A=BigInt(a);
    const b=mod((reflected?10n-A:A)-t,E);
    check(d>1n && pow(3n,E,d)===1n,"invalid horizontal period");
    if (kind==="old") {
      check([5n,7n,13n].includes(d) && H%d===0n,"unexpected shared divisor");
      check(pow(2n,12n,d)===1n,"old normalized exponent fails");
      const phase=reflected?mod(10n-A,E):A;
      check((pow(y,7n,d)*pow(2n,normalizedK,d)*pow(3n,phase,d)+1n)%d===0n,
        "old seed phase is incompatible");
    } else {
      check(kind==="direct" && gcd(d,Q)===1n,"horizontal divisor overlap");
      let p2=d-1n;
      while (p2%7n===0n) p2/=7n;
      check(pow(2n,p2,d)===1n && gcd(E,7n)===1n,"missing seventh root");
      const m=lcm(E,p2),u=inv(7n%m,m);
      const z=pow(pow(2n,K,d)*pow(3n,b,d)%d,u,d);
      prescribe(-inv(z,d),d);
    }
    prepared.push([b,d]);
  }
  check(n>H && n%6n===1n && n%H===pow(6n,t/7n,H)*y%H,"invalid root");
  for (const [,a,e,s] of vertical) {
    const d=BigInt(s),b=mod(BigInt(a)-t,BigInt(e));
    check(d<n && (pow(n,7n,d)*pow(2n,b,d)*pow(3n,L,d)+1n)%d===0n,
      "vertical replay failed");
  }
  for (const [b,d] of prepared) {
    check(d<n && (pow(n,7n,d)*pow(2n,K,d)*pow(3n,b,d)+1n)%d===0n,"horizontal replay failed");
  }
  return {K:String(K),L:String(L),differenceModulo12:String(difference),
    reflected,verticalRows:vertical.length,horizontalRows:prepared.length,
    root:String(n),rootModulus:String(Q)};
}

const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));
const horizontal=read('./cross-horizontal.json'), vertical=read('./compact-classes.json');
const params=read('./compact-parameters.json');
const output={horizontal:residueCover(horizontal),vertical:residueCover(vertical)};
const args=process.argv.slice(2);
if (!args.length) {
  for (const k of [3,7]) output[k]=cross(BigInt(k),0n,horizontal,vertical,params);
} else if (args.length===2 && args.every(x=>/^\d+$/.test(x))) {
  output.witness=cross(BigInt(args[0]),BigInt(args[1]),horizontal,vertical,params);
} else throw Error('usage: node cross.mjs [K L]');
console.log(JSON.stringify(output,null,2));
