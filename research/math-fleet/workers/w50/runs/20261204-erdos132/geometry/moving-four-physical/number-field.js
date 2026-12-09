'use strict';
const assert=require('node:assert/strict');
const G=(a,b)=>b?G(b,a%b):a<0n?-a:a,L=(a,b)=>a/G(a,b)*b;
function numberField(poly){
 const phi=poly.map(BigInt),d=phi.length-1,cache=new Map(),oneBig=1n;
 function make(v,n=1n){v=v.slice();while(v.length>d){const k=v.length-d-1,t=v.pop();if(!t)continue;
  for(let j=0;j<v.length;j++)v[j]*=phi[d];for(let j=0;j<d;j++)v[k+j]-=t*phi[j];n*=phi[d];}
  while(v.length<d)v.push(0n);const g=v.reduce(G,n)*(n<0n?-1n:1n);return {a:v.map(t=>t/g),b:n/g,toJSON(){return this.a.join(',')+'/'+this.b;}};
 }
 const F=(a,b=0,n=1)=>make([BigInt(a),BigInt(b)],BigInt(n)),O=F(1),Z=F(0),T=F(0,1);
 const add=(a,b)=>make(a.a.map((t,i)=>t*b.b+b.a[i]*a.b),a.b*b.b),sub=(a,b)=>make(a.a.map((t,i)=>t*b.b-b.a[i]*a.b),a.b*b.b);
 const mul=(a,b)=>{let v=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)v[i+j]+=a.a[i]*b.a[j];return make(v,a.b*b.b);};
 const zero=a=>a.a.every(v=>!v);
 const iq=(a,b=1n)=>{const g=G(a,b)*(b<0n?-1n:1n);return [a/g,b/g];};
 function reverse(a){
  const k=a.toJSON();if(cache.has(k))return cache.get(k);assert(!zero(a));let col=[a];for(let i=1;i<d;i++)col.push(mul(col[i-1],T));
  const D=col.reduce((s,t)=>L(s,t.b),1n);
  let A=Array.from({length:d},(_,i)=>[...col.map(c=>c.a[i]*(D/c.b)),i===0?D:0n]);
  let prev=1n;for(let i=0;i<d-1;i++){let j=i;while(j<d&&!A[j][i])j++;assert(j<d);[A[i],A[j]]=[A[j],A[i]];
   const lead=A[i][i];for(let r=i+1;r<d;r++){const q=A[r][i];for(let s=i+1;s<=d;s++){
    const u=A[r][s]*lead-q*A[i][s];assert(!(u%prev));A[r][s]=u/prev;}A[r][i]=0n;}prev=lead;
  }
  const sol=Array(d);for(let i=d-1;i>=0;i--){let [n,q]=iq(A[i][d]);for(let j=i+1;j<d;j++){const [v,w]=sol[j];[n,q]=iq(n*w-q*A[i][j]*v,q*w);}
   assert(A[i][i]);sol[i]=iq(n,q*A[i][i]);}
  const B=sol.reduce((b,c)=>L(b,c[1]),1n),ret=make(sol.map(([v,w])=>v*(B/w)),B);assert(zero(sub(mul(a,ret),O)));cache.set(k,ret);return ret;
 }
 const div=(a,b)=>mul(a,reverse(b)),pow=(a,n)=>{if(n<0)return pow(reverse(a),-n);let o=O;for(;n;n=Math.floor(n/2)){if(n%2)o=mul(o,a);a=mul(a,a);}return o;};
 const specialize=(a,q,p,mod,inv)=>{let s=0;for(let i=d-1;i>=0;i--)s=mod(s*q+Number(a.a[i]%BigInt(p)));return mod(s*inv(Number(a.b%BigInt(p))));};
 return {F,O,Z,T,fromCoefficients:make,add,sub,mul,div,pow,zero,specialize};
}
function grounding(poly,field){
 const cache=[],data=poly.map(BigInt);let p=1007,finished=false;
 function next(){
  while(++p<45000){
   let prime=true;for(let i=2;i*i<=p;i++)if(!(p%i)){prime=false;break;}if(!prime)continue;
   const pp=p,mod=a=>((a%pp)+pp)%pp;const v=data.map(t=>mod(Number(t%BigInt(pp))));if(!v.at(-1))continue;
   const evalp=(a,x)=>{let b=0;for(let i=a.length-1;i>=0;i--)b=mod(b*x+a[i]);return b;};
   let root=-1;for(let x=0;x<pp;x++)if(!evalp(v,x)&&evalp(v.slice(1).map((q,i)=>q*(i+1)),x)){root=x;break;}if(root<0)continue;
   const inv=a=>{let i=pp,j=mod(a),u=0,v=1;if(!j)throw Error('prime denominator');while(j){let q=Math.floor(i/j);[i,j]=[j,i-q*j];[u,v]=[v,u-q*v];}return mod(u);};
   return {p:pp,w:root,mod,inv};
  }finished=true;return null;
 }
 return {slice(a,b){while(cache.length<b&&!finished){const z=next();if(z)cache.push(z);}return cache.slice(a,b);},
  *[Symbol.iterator](){let i=0;while(true){if(i===cache.length){if(finished)return;const z=next();if(!z)return;cache.push(z);}yield cache[i++];}}
 };
}
function onePhase(M,poly,phasePower,cycloPower){
 const K=numberField(poly),a=K.pow(K.T,phasePower),b=K.pow(K.T,cycloPower),pins=[K.Z,...M.pins.map(([i,j])=>K.mul(K.pow(a,i),K.pow(b,j)))];
 const P=pins.map((u,i)=>i?[u,K.div(K.O,u)]:[u,u]);
 const roots=grounding(poly,K);return {torsion:1,ground:K,pinPoints:P,primes:()=>roots};
}
module.exports={numberField,grounding,onePhase};
