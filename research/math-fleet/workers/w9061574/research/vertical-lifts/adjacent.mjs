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

function adjacent(offset, second, first, params) {
  function check(b, msg) { if (!b) throw Error(msg); }
  function mod(a,n) { return (a%n+n)%n; }
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
  function lcm(a,b) { return a/gcd(a,b)*b; }
  function inv(a,m) {
    let b=m,u=1n,v=0n;
    while (b) { const q=a/b; [a,b]=[b,a%b]; [u,v]=[v,u-q*v]; }
    check(a===1n,"inverse missing"); return mod(u,m);
  }
  function pow(a,e,m) {
    let x=1n;
    for (a=mod(a,m);e;e/=2n) { if (e%2n) x=x*a%m; a=a*a%m; }
    return x;
  }
  function verifyRow(n,L,a,e,d) {
    check(pow(2n,BigInt(e),d)===1n,"2-period");
    check((pow(n,7n,d)*pow(3n,BigInt(L),d)*pow(2n,mod(BigInt(a-offset),BigInt(e)),d)+1n)%d===0n,
      "invalid translated row at "+d);
  }
  const y=BigInt(params.baseRoot), Q0=BigInt(params.rootModulus), H=Q0/6n;
  let S=BigInt(params.verticalPeriod), P=S;
  for (const [,a,e] of first) S=lcm(S,BigInt(e));
  for (const [kind,a,e,ds] of second) {
    const d=BigInt(ds), E=BigInt(e);
    check(a>=0 && a<e && gcd(E,7n)===1n,"invalid extra class");
    S=lcm(S,E);
    let t=d-1n;
    if (kind==="old") {
      check(H%d===0n,"carried modulus missing");
      while (t%7n===0n) t/=7n;
      S=lcm(S,t);
      check((pow(y,7n,d)*pow(3n,BigInt(49+offset),d)*pow(2n,BigInt(a),d)+1n)%d===0n,
        "incompatible carried divisor");
    } else check(kind==="direct","invalid row type");
    check(pow(3n,t,d)===1n,"3-period");
    P=lcm(P,t);
  }
  check(gcd(7n,S)===1n,"translation cannot be realized by a seventh root");
  const t0=7n*mod(BigInt(offset)*inv(7n,S),S);
  let n=pow(6n,t0/7n,H)*(y%H)%H, Q=H;
  function prescribe(a,d) {
    const j=mod(a-n,d)*inv(Q%d,d)%d;
    n+=Q*j; Q*=d;
  }
  prescribe(1n,6n);
  for (const [kind,a,e,ds] of second) if (kind==="direct") {
    const d=BigInt(ds), E=BigInt(e), b=mod(BigInt(a-offset),E);
    const u=inv(7n%E,E), z=pow(3n,7n,d)*pow(2n,u*b,d)%d;
    prescribe(mod(-inv(z,d),d),d);
  }
  check(n>H && n%6n===1n,"base range");
  for (const [,a,e,ds] of first) verifyRow(n,49-offset,a,e,BigInt(ds));
  for (const [,a,e,ds] of second) verifyRow(n,49,a,e,BigInt(ds));
  return {firstVertical:49-offset,secondVertical:49,offset,firstRows:first.length,
    secondRows:second.length,carriedSecondRows:second.filter(z=>z[0]==="old").length,
    root:n.toString(),rootModulus:Q.toString(),commonPeriod:P.toString(),oldRootTranslation:t0.toString()};
}

const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));
const first=read('./compact-classes.json'), params=read('./compact-parameters.json');
const extra=read('./adjacent-rows.json');
const receipt={firstCover:residueCover(first)};
for (const [key,offset] of [['plus',1],['minus',-1]]) {
  const rows=extra[key];
  receipt[key]={cover:residueCover(rows),...adjacent(offset,rows,first,params)};
}
console.log(JSON.stringify(receipt,null,2));
