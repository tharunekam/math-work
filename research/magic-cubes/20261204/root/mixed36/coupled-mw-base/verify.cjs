'use strict';
const gs=[[[2,9],[15,16]],[[2,33],[15,34]],[[9,33],[16,34]]],Ds=[721,35929,35208];
function modJ(a,p){return (a%p+p)%p;}
function gcdJ(a,b){while(b)[a,b]=[b,a%b];return a;}
function primeJ(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true;}
function factorsJ(n){const a=[];for(let i=2;i*i<=n;i++)if(n%i===0){a.push(i);while(n%i===0)n/=i;}if(n>1)a.push(n);return a;}
function localJ(p){
 const N=p+1,iv=new Int32Array(p),cb=new Int32Array(p),ic=new Int32Array(p);iv[1]=1;
 for(let i=2;i<p;i++)iv[i]=modJ(-Math.floor(p/i)*iv[p%i],p);
 for(let i=0;i<p;i++){cb[i]=i*i%p*i%p;ic[cb[i]]=i;}
 const f=factorsJ(N),ct=Ds.map(d=>ic[d%p]);
 function encode(x,y,c){const u=iv[modJ(y-x,p)],X=(12*c%p)*u%p,Y=(36*(x+y)%p)*u%p;
  return 1+X*p+Y;}
 function add(P,Q){if(!P)return Q;if(!Q)return P;
  const u=Math.floor((P-1)/p),v=(P-1)%p,x=Math.floor((Q-1)/p),y=(Q-1)%p;
  if(u===x&&(v+y)%p===0)return 0;
  const l=u===x?3*(u*u%p)*iv[2*v%p]%p:modJ((y-v)*iv[modJ(x-u,p)],p);
  const z=modJ(l*l-u-x,p);return 1+z*p+modJ(l*(u-z)-v,p);}
 function mul(P,k){let r=0;while(k){if(k%2)r=add(r,P);P=add(P,P);k=Math.floor(k/2);}return r;}
 let g=0;for(let x=0;x<p;x++){const y=ic[(cb[x]+1)%p],P=encode(x,y,1);if(f.every(q=>mul(P,N/q)!==0)){g=P;break;}}
 if(!g||mul(g,N)!==0)throw Error('generator');
 const log=new Map();let T=0;for(let i=0;i<N;i++){log.set(T,i);T=add(T,g);}if(T!==0||log.size!==N)throw Error('incomplete discrete logs');
 const a=gs.map((v,i)=>v.map(([x,y])=>log.get(encode(x%p,y%p,ct[i]))));
 const h=a.map(v=>gcdJ(N,gcdJ(...v)));
 const eligible=[[0,0,0]];
 for(let x=0;x<p;x++){const y=ic[(cb[x]+Ds[0])%p],z=ic[(cb[x]+Ds[1])%p],
   r=[log.get(encode(x,y,ct[0])),log.get(encode(x,z,ct[1])),log.get(encode(y,z,ct[2]))];
   if(r.some(v=>v===undefined))throw Error('invalid local triple');if(r.every((t,j)=>t%h[j]===0))eligible.push(r.map((t,j)=>t/h[j]));}
 return {p,N,a:a.map((v,i)=>v.map(t=>t/h[i])),h,eligible};
}
function ruleJ(loc,M){const {p,N,a,h,eligible}=loc,m=h.map(v=>gcdJ(N/v,M)),[k,l,n]=m, flags=new Uint8Array(k*l*n);
 for(const [x,y,z] of eligible)flags[((x%k)*l+y%l)*n+z%n]=1;
 if(flags.every(x=>x))return null;
 const info={p,h,moduli:m,allowed:flags.reduce((a,b)=>a+b,0),total:k*l*n,cyclic_generators:a};
 const tab=a.map((v,i)=>Array.from({length:M*M},(_,j)=>
   (v[0]*Math.floor(j/M)+v[1]*(j%M))%m[i]));
 return {info,pass:v=>!!flags[(tab[0][v[0]*M+v[1]]*l+tab[1][v[2]*M+v[3]])*n+tab[2][v[4]*M+v[5]]]};
}
function enumerateJ(m){const a=[];for(let t=0;t<m**6;t++){let q=t,v=[];for(let i=0;i<6;i++){v.unshift(q%m);q=Math.floor(q/m);}a.push(v);}return a;}
function liftJ(rows,m){const M=2*m,out=[];for(const v of rows)for(let x=0;x<64;x++)out.push(v.map((a,i)=>a+((x>>i)&1)*m));return out;}

function dirJ(p,d){
 const I=new Array(p);for(let t=1;t<p;t++)for(let u=1;u<p;u++)if(t*u%p===1){I[t]=u;break;}
 const O=p*p;function coord(P){if(P===O)return[1,p-1,0];return[Math.floor(P/p),P%p,1];}
 function norm(x,y,z){x=modJ(x,p);y=modJ(y,p);z=modJ(z,p);if(!z){
   if(!x||!y||(x+y)%p!==0)throw Error('unexpected infinity');return O;}
   return x*I[z]%p*p+y*I[z]%p;}
 function evalT(a,b,c){return modJ(a[0]*b[0]*c[0]+a[1]*b[1]*c[1]-(d%p)*a[2]*b[2]*c[2],p);}
 function add(i,j){if(i===O)return j;if(j===O)return i;const P=coord(i),Q=coord(j);
   let V,a,b;if(i===j){V=P[0]?[modJ(-(P[1]**2),p),P[0]**2%p,0]:[1,0,0];
     if(evalT(P,P,V)!==0)throw Error('invalid tangent');a=3*evalT(P,V,V);b=evalT(V,V,V);}
   else{V=Q;a=evalT(P,P,Q);b=evalT(P,Q,Q);}
   const R=P.map((v,k)=>b*v-a*V[k]);return norm(R[1],R[0],R[2]);}
 function point(x,y){return norm(y,-x,1);}
 function span(U,V){const S=new Set([O]),queue=[O];for(let i=0;i<queue.length;i++)for(const g of [U,V]){
   const W=add(queue[i],g);if(!S.has(W)){S.add(W);queue.push(W);}}
   return queue;}
 function times(P,n){let v=O;for(let i=0;i<n;i++)v=add(v,P);return v;}
 return {O,point,add,times,span};
}
function directRule(p,M){
 const r=Array.from({length:p},(_,i)=>i),triples=[null];
 for(const x of r)for(const y of r)if(modJ(y**3-x**3-Ds[0],p)===0)
  for(const z of r)if(modJ(z**3-x**3-Ds[1],p)===0)triples.push([x,y,z]);
 if(triples.length!==p+1)throw Error('incorrect curve size');
 const F=Ds.map((d,i)=>{const G=dirJ(p,d),[u,v]=gs[i].map(([x,y])=>G.point(x,y));
  const K=G.span(G.times(u,M),G.times(v,M));
  return Array.from({length:M*M},(_,j)=>{const base=G.add(G.times(u,Math.floor(j/M)),G.times(v,j%M)),
   S=new Set(K.map(k=>G.add(base,k)));let mask=0n;
   for(let k=0;k<triples.length;k++){const t=triples[k],P=t===null?G.O:
     i===0?G.point(t[0],t[1]):i===1?G.point(t[0],t[2]):G.point(t[1],t[2]);if(S.has(P))mask|=1n<<BigInt(k);}
   return mask;});});
 return v=>(F[0][v[0]*M+v[1]]&F[1][v[2]*M+v[3]]&F[2][v[4]*M+v[5]])!==0n;
}

function jointCertificate(){
 const P6=[5,11,17,23,29],P12=[11,23,47],expected=[[0,0,0,0,0,0],[0,1,0,1,0,1],[1,0,1,0,1,0]];
 const sort=a=>a.map(v=>v.join(',')).sort().join(';');
 let v=enumerateJ(6);const steps=[];
 for(const [M,ps] of [[6,P6],[12,P12]]){
  if(M===12)v=liftJ(v,6);
  const stages=[];for(const p of ps){
   const rule=ruleJ(localJ(p),M),oracle=directRule(p,M),initial=v.length;
   const w=v.filter(t=>{const a=rule.pass(t),b=oracle(t);if(a!==b)throw Error('arithmetic mismatch');return a;});
   stages.push({...rule.info,initial,remaining:w.length});v=w;
  }
  if(sort(v)!==sort(expected))throw Error('unrecognized classes');
  steps.push({M,stages,classes:v});
 }return steps;
}
console.log(JSON.stringify(jointCertificate(),null,2));
