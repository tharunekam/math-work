// Exact transverse Bose--Chowla norm example over GF(7^21), using polynomial arithmetic.
const P = 7;
const D = 21;
function mod(x) { return (x % P + P) % P; }
function basis(i, c=1) { const z=Array(D).fill(0); z[i]=c; return z; }
const one=basis(0), x=basis(1), zero=basis(0,0);
function add(a,b) { return a.map((v,i)=>mod(v+b[i])); }
function scale(a,k) { return a.map(v=>mod(k*v)); }
function same(a,b) { return a.length===b.length && a.every((v,i)=>v===b[i]); }
function times(a,b) {
  const c=Array(2*D-1).fill(0);
  for(let i=0;i<D;i++) for(let j=0;j<D;j++) c[i+j]+=a[i]*b[j];
  // F = (X^7-4X)^3-2, so X^21 = 5 X^15 + X^9 + X^3 + 2 modulo F.
  for(let k=c.length-1;k>=D;k--) {
    const z=mod(c[k]);
    c[k-6]+=5*z; c[k-12]+=z; c[k-18]+=z; c[k-21]+=2*z;
  }
  return c.slice(0,D).map(mod);
}
function pow(a,n) {
  let v=one;
  for(;n>0n;n>>=1n) { if(n&1n) v=times(v,a); a=times(a,a); }
  return v;
}
function trimmed(a) { while(a.length && a[a.length-1]===0) a.pop(); return a; }
function gcdPoly(a,b) {
  a=trimmed(a.slice()); b=trimmed(b.slice());
  while(b.length) {
    const q=a.slice(), lead=b[b.length-1];
    while(q.length>=b.length) {
      let z=0; while(mod(z*lead)!==q[q.length-1]) z++;
      const off=q.length-b.length;
      for(let i=0;i<b.length;i++) q[off+i]=mod(q[off+i]-z*b[i]);
      trimmed(q);
    }
    a=b; b=q;
  }
  return a;
}
function must(b,msg) { if(!b) throw Error(msg); }
const f=Array(22).fill(0);
f[21]=1;f[15]=2;f[9]=6;f[3]=6;f[0]=5;
must(same(pow(x,7n**21n),x),'Frobenius period');
for(const r of [3,7]) {
  must(gcdPoly(f,add(pow(x,7n**BigInt(D/r)),scale(x,-1))).length===1,'Rabin irreducibility');
}
const a=scale(add(pow(x,7n),scale(x,-4)),2);
const theta=scale(a,4);
must(same(pow(a,3n),scale(one,2)) && same(pow(a,7n),theta),'old cubic generator');
must(same(add(pow(x,7n),scale(x,-4)),theta),'Artin-Schreier equation');
const order=7n**21n-1n, oldOrder=342n, relativeExponent=order/oldOrder;
const points=Array.from({length:7},(_,t)=>add(x,scale(one,t)));
const images=Array.from({length:7},(_,t)=>add(theta,scale(one,4*t)));
for(let t=0;t<7;t++) must(same(pow(points[t],relativeExponent),images[t]),'norm identity');
let transversePairs=0;
for(let s=0;s<7;s++) for(let t=0;t<s;t++) {
  const ratio=times(points[s],pow(points[t],order-1n));
  must(!same(pow(ratio,oldOrder),one),'repeated old-subfield coset');
  transversePairs++;
}
const factors=[2n,3n,3n,19n,29n,4733n,11898664849n];
must(factors.reduce((a,b)=>a*b,1n)===order,'group order factorization');
for(const p of new Set(factors)) {
  for(let j=2n;j*j<=p;j++) must(p%j!==0n,'nonprime factor');
}
let pair=null;
for(let t=0;t<7&&!pair;t++) for(let s=0;s<7&&!pair;s++) {
  if(s===t)continue;
  const g=times(points[s],pow(points[t],order-1n));
  if(![...new Set(factors)].every(p=>!same(pow(g,order/p),one)))continue;
  const g0=pow(g,relativeExponent),base=pow(images[t],oldOrder-1n);
  const target=images.map(v=>times(v,base));
  const oldLogs=Array(7).fill(-1);
  let value=one;
  for(let k=0n;k<oldOrder;k++) {
    for(let i=0;i<target.length;i++) if(same(value,target[i])) oldLogs[i]=Number(k);
    value=times(value,g0);
  }
  must(!oldLogs.includes(-1)&&oldLogs[t]===0&&oldLogs[s]===1,'normalized logarithms');
  pair={zero_parameter:t,one_parameter:s,old_normalized_logs:oldLogs};
}
must(pair && pair.zero_parameter===0 && pair.one_parameter===1,'designated primitive pair');
const g=times(points[1],pow(points[0],order-1n)),inv=pow(points[0],order-1n);
const upper=[0n,1n,823543n,283785838735243532n,678223072849n,350485681947581864n,287810490553863326n];
for(let t=0;t<upper.length;t++) {
  must(same(pow(g,upper[t]),times(points[t],inv)),'upper discrete log');
  must(Number(upper[t]%oldOrder)===pair.old_normalized_logs[t],'absolute lower residue');
}
pair.upper_normalized_logs=upper.map(String);
const receipt={characteristic:7,old_field_degree:3,new_field_degree:21,
  modulus:'(X^7-4X)^3-2',rabin_irreducibility:true,upper_group_order:String(order),
  distinct_norm_images:7,distinct_subfield_coset_pairs:transversePairs,
  group_order_prime_factors:factors.map(String),normalized_primitive_pair:pair};
console.log(JSON.stringify(receipt,null,2));
