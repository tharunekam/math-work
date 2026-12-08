"use strict";
const P=require('../verify_eight_seven_chords.js').integerPolynomials();
function genericOrbit(){

const c=n=>n?[BigInt(n)]:[],x=[0n,1n],x2=[0n,0n,1n],add=P.add,sub=P.sub,mul=P.mul,sc=(a,n)=>a.map(z=>z*BigInt(n));
const chi=sub(c(4),x2),K=[c(4),sub(c(2),x),add(c(2),x),chi,x2,sub(add(c(10),x),sc(x2,2)),sub(c(8),x2),sub(sub(c(10),x),sc(x2,2))];
const factor=z=>{if(z.length<2)return z;return P.quo(z,P.gcd(z,z.slice(1).map((v,i)=>v*BigInt(i+1))));};
function allowed(F,a,labels){
 if(F.length===1)return c(1);const d=labels.map(l=>sub(a,l));if(d.some(p=>!p.length))return F;
 if(!F.length)return factor(d.reduce(mul,c(1)));
 let prod=c(1),rem=F;
 for(const z of d){const g=P.gcd(rem,z);if(g.length>1){prod=mul(prod,g);rem=P.quo(rem,g);}if(rem.length===1)break;}
 return P.prim(prod);
}
let bad=chi;for(let i=0;i<8;i++)for(let j=0;j<i;j++)bad=mul(bad,sub(K[i],K[j]));bad=factor(bad);
const rows=[],gens=[];for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){
 const s=add(K[i],K[j]),a=sub(K[j],K[i]),b=sub(s,sc(K[k],2)),w=sub(mul(x,b),a);
 let F=factor(sub(mul(chi,sub(sc(sub(s,c(2)),8),mul(a,a))),mul(sub(sc(b,2),mul(x,a)),sub(sc(b,2),mul(x,a)))));
 F=allowed(F,sub(s,K[k]),K);F=allowed(F,sub(s,w),K.map(q=>sc(q,2)));F=allowed(F,add(s,w),K.map(q=>sc(q,2)));
 if(!F.length)gens.push([i,j,k]);else {F=P.without(F,bad);if(F.length>1)rows.push({f:F,code:[i,j,k]});}
}
function atoms(polys){let out=[];for(let f of polys){let next=[];for(const a of out){if(f.length<2){next.push(a);continue;}
 let d=P.gcd(a,f);if(d.length<2)next.push(a);else{next.push(d);let rem=P.quo(a,d);if(rem.length>1)next.push(rem);f=P.quo(f,d);}}
 if(f.length>1)next.push(f);out=next;}return out;}
const aa=atoms(rows.map(q=>q.f)).map(f=>({f:f.map(String),n:gens.length+rows.filter(r=>P.gcd(f,r.f).length===f.length).length}));
const ex=aa.filter(v=>v.n>10);if(ex.length!==1||ex[0].f.join(',')!=='-3,0,1')throw Error('unsettled rank support');
return {genericTriples:gens,isolatedTriples:rows.length,atoms:aa,wide:ex,paletteDifferences:K.flatMap((v,i)=>K.slice(0,i).map(w=>P.prim(sub(v,w)).map(String)))};

}

function specialize(kind){
 let s0=0n,s1=0n;const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
 function q(a,b=0n,d=1n){if(!d)throw Error('zero denominator');const g=gcd(gcd(a,b),d)*(d<0n?-1n:1n);return[a/g,b/g,d/g];}
 const zero=q(0n),one=q(1n),of=x=>q(BigInt(x)),key=x=>x.join('/'),eq=(a,b)=>key(a)===key(b),nx=(a,n)=>q(a[0]*BigInt(n),a[1]*BigInt(n),a[2]);
 const ad=(x,y)=>q(x[0]*y[2]+y[0]*x[2],x[1]*y[2]+y[1]*x[2],x[2]*y[2]),su=(x,y)=>ad(x,nx(y,-1));
 const mu=(x,y)=>q(x[0]*y[0]+s0*x[1]*y[1],x[0]*y[1]+x[1]*y[0]+s1*x[1]*y[1],x[2]*y[2]);
 function inverse(x){return q(x[2]*(x[0]+s1*x[1]),-x[2]*x[1],x[0]*x[0]+s1*x[0]*x[1]-s0*x[1]*x[1]);}
 const dv=(x,y)=>mu(x,inverse(y)),sq=x=>mu(x,x);
 let t;if(kind==='3/2')t=q(3n,0n,2n);else if(kind==='5/3')t=q(5n,0n,3n);else{s0=kind==='sqrt3'?3n:4n;s1=kind==='sqrt3'?0n:-1n;t=q(0n,1n);}
 const chi=su(of(4),sq(t)),oz=[of(4),su(of(2),t),ad(of(2),t),chi,sq(t)];
 const K=[...new Map([...oz,su(ad(of(10),t),nx(sq(t),2)),su(of(8),sq(t)),su(su(of(10),t),nx(sq(t),2))].map(v=>[key(v),v])).values()],known=new Set(K.map(key));
 const dirs=[[one,zero],[nx(one,-1),zero],[zero,one],[zero,nx(one,-1)],[nx(one,-1),t],[one,nx(t,-1)]];
 const siteKey=(B,a,b)=>[key(B),key(a),key(b)].join(';');
 const norm=(a,b)=>dv(ad(sq(a),dv(sq(su(nx(b,2),mu(t,a))),chi)),of(4));
 const candidates=new Map(),origin=siteKey(one,zero,zero);
 const seed=[su(of(6),sq(t)),su(ad(of(4),t),sq(t)),of(2)],sk=siteKey(...seed);
 function register(B,a,b){if(eq(B,of(2))||!eq(su(B,one),norm(a,b)))return;
  const k=siteKey(B,a,b);if(candidates.has(k))return;
  const spokes=dirs.map(([l,m])=>su(B,ad(mu(l,a),mu(m,b)))),fresh=new Set(spokes.map(key).filter(e=>!known.has(e)));
  const ds=key(norm(su(a,seed[1]),su(b,seed[2])));if(ds!==key(zero)&&!known.has(ds))fresh.add(ds);
  if(fresh.size<=8-K.length)candidates.set(k,{B,a,b,fresh:[...fresh]});}
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let l=j+1;l<6;l++){
  const A=dirs[i],V=dirs[j].map((v,m)=>su(v,A[m])),W=dirs[l].map((v,m)=>su(v,A[m]));
  const det=su(mu(V[0],W[1]),mu(V[1],W[0])),id=inverse(det);
  for(const r of K)for(const s of K)for(const z of K){
   const d=su(r,s),e=su(r,z),a=mu(su(mu(d,W[1]),mu(e,V[1])),id),b=mu(su(mu(V[0],e),mu(W[0],d)),id);
   register(ad(r,ad(mu(A[0],a),mu(A[1],b))),a,b);
  }
 }
 if(!candidates.has(sk))throw Error('witness missing');
 const pool=[...candidates].filter(([k])=>k!==sk).map(q=>q[1]);let maximum=1;
 function walk(picked,start,labels){maximum=Math.max(maximum,picked.length+1);
  for(let i=start;i<pool.length;i++){const ext=new Set([...labels,...pool[i].fresh]);
   for(const j of picked){const D=key(norm(su(pool[i].a,pool[j].a),su(pool[i].b,pool[j].b)));if(!known.has(D))ext.add(D);}
   if(ext.size<=8-K.length)walk([...picked,i],i+1,ext);}}
 walk([],0,[]);return {kind,labels:K.length,offCircleCandidates:candidates.size,maximumIncludingSeed:maximum};}

const special=['3/2','5/3','quadratic','sqrt3'].map(specialize);
if(special.some(v=>6+v.maximumIncludingSeed>=17))throw Error('exceptional population');
console.log(JSON.stringify({generic:genericOrbit(),special},null,2));
