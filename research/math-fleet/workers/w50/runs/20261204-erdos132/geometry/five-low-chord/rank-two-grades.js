'use strict';
function fixedLowChordSeed(M,x,y) {
 const {prime,mod,k,inv,pins,labels,det}=M,t=mod(x*x+k*y*y);
 const L=labels.map(a=>mod(a[0]+a[1]*x+a[2]*y+a[3]*t)),index=new Map(L.map((h,i)=>[h,i]));
 if(index.size!==8||index.has(0))return null;
 const p=pins[0],sub=(a,b)=>a.map((z,i)=>mod(z-b[i])),e=sub(pins[1],p),f=sub(pins[2],p),id=inv(mod(2*k*det(e,f)));
 const words=[];for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let l=0;l<8;l++){
  const a=mod(L[i]-L[j]),b=mod(L[i]-L[l]),v=[mod(k*mod(f[1]*a-e[1]*b)*id),mod((e[0]*b-f[0]*a)*id)];
  const ds=pins.map(p=>index.get(mod((v[0]-p[0])**2+k*(v[1]-p[1])**2)));
  if(ds.every(h=>h!==undefined)&&ds[0]===i&&ds[1]===j&&ds[2]===l)words.push(ds.reduce((s,h)=>s*8+h,0));
 }
 return {x,y,words};
}
function finiteLowChordTransfer(order,gap,K,model,clique) {
 const mods=new Map(),cache=new Map();
 const primes=[1009,2017,2521,2689,2857,3361,3697,4159,4201,4999,5293,6553,7057,7561,8191,8737,9241,9829,10081];
 function chart(p) {
  if(mods.has(p))return mods.get(p);
  if((p-1)%order||Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(j=>p%j===0)){mods.set(p,null);return null;}
  const M=model(order,gap,p),S=Array(p).fill(-1);for(let a=0;a<p;a++)S[M.mod(a*a)]=a;
  const red=q=>Number((q.reduceRight((v,z)=>v*BigInt(M.u)+z,0n)%BigInt(p)+BigInt(p))%BigInt(p));
  if(K.d===3&&M.mod(M.u**3+M.u**2-2*M.u-1)!==0)throw Error('noncubic reduction');
  const v={M,red,S};mods.set(p,v);return v;
 }
 function probe(r,p) {
  const c=chart(p);if(!c)return null;const {M,red,S}=c,{mod,inv}=M,g=r.g.map(red),D=red(r.D);if(!D||!g.at(-1))return null;
  const roots=[];if(g.length===2)roots.push(mod(-g[0]*inv(g[1])));
  else{const disc=mod(g[1]*g[1]-4*g[0]*g[2]),s=S[disc];if(s<0)return null;
   const c=inv(mod(2*g[2]));roots.push(mod((-g[1]+s)*c));if(s)roots.push(mod((-g[1]-s)*c));}
  const qo=r.q.slice(1).map(v=>v.map(red)),di=inv(D);let worst=0;
  for(const z of roots){const [x,y,t]=qo.map(v=>mod(mod(v[0]+v[1]*z)*di));if(t!==mod(x*x+M.k*y*y))throw Error('lifted paraboloid');
   const key=p+','+x+','+y;if(!cache.has(key)){const s=fixedLowChordSeed(M,x,y);cache.set(key,s?5+clique(M,s):null);}
   const n=cache.get(key);if(n===null||n>=17)return null;worst=Math.max(worst,n);
  }
  return worst;
 }
 return r=>{for(const p of primes){const n=probe(r,p);if(n!==null)return {p,n};}return null;};
}
function rankTwoSlice(order,gap,start,stop,H,solve,model,clique) {
 const K=H(order,gap),grade=finiteLowChordTransfer(order,gap,K,model,clique);
 const out={start,stop,counts:{},fieldProbes:{},max:0,open:[]};
 for(let w=start;w<stop;w++){const r=solve(K,K.tables[0][w>>3],K.tables[1][(w>>6)*8+(w&7)],w);
  out.counts[r.type]=(out.counts[r.type]||0)+1;if(r.type!=='finite')continue;
  const z=grade(r);if(z){out.fieldProbes[z.p]=(out.fieldProbes[z.p]||0)+1;out.max=Math.max(out.max,z.n);}else out.open.push(w);
 }
 return out;
}
module.exports={fixedLowChordSeed,finiteLowChordTransfer,rankTwoSlice};
