import {readFileSync} from "node:fs";

function exactAngularAudit() {
  const dims = [4, 2, 4, 6];
  const orders = [8, 3, 5, 7];
  const degree = dims.reduce((a,b) => a*b, 1);
  const gcd = (a,b) => b ? gcd(b,a%b) : Math.abs(a);
  const unique = set => [...set].sort((a,b) => a-b);
  const constant = [[1,0,0,0,0]];
  // Coordinates follow the independent factors zeta8, zeta3, zeta5 and zeta7.
  const roots = [
    [2, [[1,1,0,0,0],[1,7,0,0,0]]],
    [3, [[-1,2,1,0,0],[1,2,2,0,0]]],
    [5, [[1,0,0,0,0],[2,0,0,1,0],[2,0,0,4,0]]],
    [7, [1,2,4,3,5,6].map((v,i) => [i<3?-1:1,2,0,0,v])]
  ];
  function multiply(a,b) {
    const r=[];
    for (const u of a) for (const v of b)
      r.push([u[0]*v[0],...orders.map((m,i)=>(u[i+1]+v[i+1])%m)]);
    return r;
  }
  function reduceExponent(j, t) {
    const n=orders[j], k=((t%n)+n)%n;
    if (j===0) return [[k%4,k<4?1:-1]];
    if (k<n-1) return [[k,1]];
    return Array.from({length:n-1},(_,i)=>[i,-1]);
  }
  const reductions = orders.map((m,j) => Array.from({length:m},(_,i)=>reduceExponent(j,i)));
  function vector(terms) {
    const v=Array(degree).fill(0);
    for (const [coeff,e0,e1,e2,e3] of terms)
      for (const [i,a] of reductions[0][e0]) for (const [j,b] of reductions[1][e1])
        for (const [k,c] of reductions[2][e2]) for (const [l,d] of reductions[3][e3])
          v[((i*2+j)*4+k)*6+l] += coeff*a*b*c*d;
    if (!v.every(Number.isSafeInteger)) throw Error("integer overflow");
    return v;
  }
  for (const [d,r] of roots) {
    const sq=vector(multiply(r,r));
    if (sq[0]!==d || sq.slice(1).some(x=>x)) throw Error("incorrect radical "+d);
  }
  function trace(j) {
    return [1,-1].map(sign=>[1,...orders.map(m=>((sign*j%m)+m)%m)]);
  }
  const normalized = v => {
    const g=v.reduce(gcd,0);
    return [g,g?v.map(x=>x/g).join(","):""];
  };
  const affine=new Map(), constants=new Set(), translated=new Set(), pairs=new Set();
  let total=0;
  for (let bits=0;bits<16;bits++) {
    let rad=constant, d=1;
    roots.forEach(([p,r],i)=>{if(bits>>i&1){rad=multiply(rad,r);d*=p}});
    for (let j=0;j<=420;j++) {
      const v=vector(multiply(rad,trace(j))), m=840/gcd(840,j);
      const [g,key]=normalized(v.slice(1));
      total++;
      if (!g){constants.add(m);continue}
      if (!affine.has(key)) affine.set(key,[]);
      affine.get(key).push([m,v[0],g,d,j]);
    }
  }
  for (const m of constants) translated.add(m);
  for (const rows of affine.values()) for (let i=0;i<rows.length;i++) for (let j=i+1;j<rows.length;j++){
    const [a,ca,ga]=rows[i], [b,cb,gb]=rows[j];
    if (BigInt(ca)*BigInt(gb)!==BigInt(cb)*BigInt(ga)){translated.add(a);translated.add(b);pairs.add([Math.min(a,b),Math.max(a,b)].join(","))}
  }
  // Test zero translation independently using T(z)^2 = T(z^2)+2.
  const squared=new Map(), proportional=new Set();
  for (let k=0;k<=30;k++){
    const m=60/gcd(60,k), j=14*k, v=vector(trace(2*j));
    v[0]+=2;
    if (!v.slice(1).some(x=>x)) continue;
    const [g,key]=normalized(v);
    if (!squared.has(key)) squared.set(key,[]);
    squared.get(key).push([m,g]);
  }
  for (const rows of squared.values()) for (const [a,ga] of rows) for(const [b,gb] of rows)
    if (ga!==gb){proportional.add(a);proportional.add(b)}
  // An external unit-radius chord now needs only 5 nonrational host orders and
  // 9 unsigned values of the squared comparison direction in mu12 union mu5.
  const bgcd=(a,b)=>b===0n?(a<0n?-a:a):bgcd(b,a%b);
  function Q(n,d=1n){
    n=BigInt(n);d=BigInt(d);
    if(!d)throw Error("zero denominator");
    if(d<0n){n=-n;d=-d}
    const g=bgcd(n,d);return [n/g,d/g];
  }
  const add=(a,b)=>Q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
  const sub=(a,b)=>Q(a[0]*b[1]-a[1]*b[0],a[1]*b[1]);
  const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
  const div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
  const str=a=>a[1]===1n?String(a[0]):a[0]+"/"+a[1];
  function root(n){
    if (n<0n) return null;
    if (n<2n) return n;
    let x=n,y=(x+1n)/2n;
    while (y<x){x=y;y=(x+n/x)/2n}
    return x*x===n?x:null;
  }
  function quadratic(A,B,C){
    if (!A[0])return B[0]?[div(sub(Q(0),C),B)]:[];
    const disc=sub(mul(B,B),mul(Q(4),mul(A,C)));
    const u=root(disc[0]),v=root(disc[1]);
    if(u===null||v===null)return [];
    const den=mul(Q(2),A),minus=sub(Q(0),B);
    return (u?[Q(u,v),Q(-u,v)]:[Q(0)]).map(t=>div(add(minus,t),den));
  }
  function solveShell(x,x2,y) {
    const eq=x.map((v,i)=>[2*v,-y[i],-x2[i]]);
    const p=eq.findIndex((r,i)=>i>0&&(r[0]||r[1]));
    if(p<0)throw Error("nonrational host required");
    const [L,M,N]=eq[p],k=eq.findIndex(([l,m],i)=>i>0&&L*m-M*l!==0);
    let possible=[];
    if(k>=0){
      const [l,m,n]=eq[k],den=L*m-M*l;
      possible=[[Q(N*m-M*n,den),Q(L*n-N*l,den)]];
    }else if(M){
      const B=2*x[0]*M+L*y[0],C=x2[0]*M-N*y[0];
      possible=quadratic(Q(M),Q(B),Q(C)).map(a=>[a,div(sub(Q(N),mul(Q(L),a)),Q(M))]);
    }else if(y[0]){
      const a=Q(N,L), h=div(add(add(mul(a,a),mul(Q(2*x[0]),a)),Q(x2[0])),Q(y[0]));
      possible=[[a,h]];
    }
    const out=[];
    for(const [a,h] of possible){
      if(h[0]<=0n)continue;
      if(x.some((v,i)=>add(sub(add(Q(x2[i]),mul(Q(2*v),a)),mul(Q(y[i]),h)),i?Q(0):mul(a,a))[0]!==0n))continue;
      const sum=add(a,Q(2)),radii=quadratic(Q(1),sub(Q(0),sum),h);
      if(!radii.length||sum[0]<=0n)continue;
      const small=radii[radii.length-1],large=radii[0];
      if(str(small)==="1"&&str(large)==="1")continue;
      out.push([str(small),str(large)]);
    }
    return out;
  }
  const shellRows=[],hostOrders=[5,8,10,12,24];
  let systems=0;
  for(const n of hostOrders){
    const x=vector(trace(840/n)),x2=vector(trace(2*840/n));x2[0]+=2;
    for(let j=0;j<=420;j++){
      const q=840/gcd(840,j);
      if(12%q!==0&&5%q!==0)continue;
      systems++;
      const y=vector(trace(j));y[0]+=2;
      for(const radii of solveShell(x,x2,y))shellRows.push([n,q,j/gcd(840,j),...radii]);
    }
  }
  return {shell_systems:systems,shell_rows:shellRows,tensor_degrees:dims,exact_coefficients:degree,irrational_and_rational_rows:total,
    constant_trace_orders:unique(constants),nonzero_translation_orders:unique(translated),
    squared_trace_nontrivial_orders:unique(proportional),distinct_order_pairs:[...pairs].map(s=>s.split(",").map(Number)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]),
    total_possible_orders:unique(new Set([...translated,...proportional]))};
}

const actual=exactAngularAudit();
const original=JSON.parse(readFileSync(new URL("angular-resonances.json",import.meta.url),"utf8"));
const shells=JSON.parse(readFileSync(new URL("rational-shells.json",import.meta.url),"utf8"));
const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
const rows=x=>x.map(v=>JSON.stringify(v)).sort();
if(!eq(actual.constant_trace_orders,original.constant_trace_orders) ||
   !eq(actual.nonzero_translation_orders,original.nonzero_translation_angular_orders) ||
   !eq(actual.distinct_order_pairs,original.translated_pairs_of_nonconstant_orders) ||
   !eq(actual.total_possible_orders,original.union_orders) ||
   !eq(rows(actual.shell_rows),rows(shells.matches_with_canonical_chord_exponent_one)) ||
   actual.squared_trace_nontrivial_orders.length) throw Error("independent angular comparison failed");
console.log(JSON.stringify(actual,null,2));
