import {factor,split} from './orbit-sieve.mjs';
import {phaseGraph} from '../exact-stars.mjs';
const mod=(x,n)=>(x%n+n)%n,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
export function fourth(){
 const orders=new Set;for(let mask=0;mask<64;mask++){const p=[3,5,7,11,13,17].filter((_,i)=>mask>>i&1);if(p.reduce((s,p)=>s+p-2,0)>16)continue;
 const R=p.reduce((s,p)=>s*p,2),base=42*R/gcd(42,R);for(const d of [1,2,3,4])for(let v=1;v<=base*d;v++)if(base*d%v===0&&42%v!==0)orders.add(v);}
 const ns=[...orders].sort((a,b)=>a-b),G=phaseGraph(42),hs=[1,19,23,29,31],out=[];
 for(const r of [4,9]){let tested=0;const passed=[];for(const n of ns){const L=n*42/gcd(42,n),step=L/n,scale=L/42,fs=[split(L,0),split(L,1)];
  for(let j=1;j<n;j++){if(gcd(j,n)!==1)continue;const delta=mod(j*step-(r+21)*scale,L);if(6*Math.min(delta,L-delta)>L)continue;tested++;
   function gate(F,rel){const {ell,W,pow}=F;let a,b;for(const h of hs){const v=(j,k)=>W[mod(j*scale*k,L)],pt=h=>{const X=W[mod(j*step*h,L)],T=mod(v(6,h)-v(r,h),ell),w=mod(v(3,h)-v(6,h)-v(7,h),ell);return [mod(X-T,ell),w];};
      if(gcd(L,h)!==1)throw Error('bad Galois action');const [x,w]=pt(h),[y,wc]=pt(-h),u=x*(rel?wc:1)%ell,vv=y*(rel?w:1)%ell;if(h===1){a=u;b=vv;if(pow(u,L)!==pow(vv,L))return false;}else if(u*pow(b,h)%ell!==vv*pow(a,h)%ell)return false;}return true;}
   if([true,false].some(rel=>fs.every(F=>gate(F,rel))))passed.push([n,j]);
  }}
  const w=G.w,Y=G.minus(w[3],w[6]),Z=G.plus(Y,w[r]),S=[G.z,w[0],w[7],w[3],Y,Z];const edges=G.edges(S)[5],grid=[];
  for(let j=0;j<42;j++){const x=G.plus(Z,w[j]);if(!S.some(y=>G.key(x)===G.key(y))&&G.valid([...S,x]))grid.push(j);}
  out.push({r,tested,passed,grid,edges});
 }return {orders:ns,out};
}