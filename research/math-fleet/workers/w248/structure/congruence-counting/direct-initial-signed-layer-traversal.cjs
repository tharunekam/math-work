'use strict';
function physicalInitialLayers(n,K){
 if(n<3||n>8000||K<2||K>34||!Number.isInteger(n)||!Number.isInteger(K))throw Error('unsupported modulus or depth');
 const mod=x=>(x%n+n)%n,neg=x=>x?n-x:0;
 function key(a,b,c,d){const p=((a*n+b)*n+c)*n+d,q=((neg(a)*n+neg(b))*n+neg(c))*n+neg(d);return Math.min(p,q);}
 let u=0,v=1;for(let i=0;i<K+4;i++)[u,v]=[v,u+v];const total=2*u-6;
 let size=16;while(size*0.72<total)size*=2;
 const keys=new Float64Array(size),dist=new Uint8Array(size),mask=size-1;
 function slot(k){let z=(k>>>0)^Math.imul(Math.floor(k/4294967296),0x9e3779b1);z=Math.imul(z^(z>>>16),0x85ebca6b);z=Math.imul(z^(z>>>13),0xc2b2ae35);let i=(z^(z>>>16))&mask;while(keys[i]&&keys[i]!==k)i=(i+1)&mask;return i;}
 const hist=new Float64Array(K+1),mu=new Uint8Array(n).fill(255); let enumerated=0,distinct=0;
 function add(a,b,c,d,h){if(h>K)return;enumerated++;if(c&&mod(c)===0&&mod(d)===mod(a)&&(mod(a)===1||mod(a)===n-1)){const e=mod(mod(a)===1?b:-b);mu[e]=Math.min(mu[e],h);}
  const k=key(mod(a),mod(b),mod(c),mod(d)),i=slot(k);if(!keys[i]){keys[i]=k;dist[i]=h;hist[h]++;distinct++;}else if(h<dist[i]){hist[dist[i]]--;dist[i]=h;hist[h]++;}}
 function walk(a,b,c,d,h,s){
  if(h>=K)return;const f=b+s*a,g=d+s*c;add(a,f,c,g,h+1);add(f,-a,g,-c,h+2);
  walk(a,f,c,g,h+1,s);if(h+2>K)return;
  const j=-a+s*f,l=-c+s*g;add(j,-f,l,-g,h+2);add(f,j,g,l,h+3);
  walk(j,-f,l,-g,h+2,-s);
 }
 add(1,0,0,1,0);add(0,-1,1,0,1);walk(1,0,0,1,0,1);walk(1,0,0,1,0,-1);
 if(enumerated!==total)throw Error('integral coverage');const signed=[...hist].map(v=>2*v);for(let e=0;e<n;e++){const k=Math.min(e,n-e),p=Math.min(k,mu[e]),q=Math.min(k+2,mu[e]);if(p<=K)signed[p]--;if(q<=K)signed[q]++;}if(signed[0]!==1||hist.reduce((a,b)=>a+b,0)!==distinct)throw Error('histogram');return {n,K,integralProjectiveBall:total,physicalProjectiveBall:distinct,projective:[...hist],signed};}
if(require.main===module)console.log(JSON.stringify(physicalInitialLayers(Number(process.argv[2]),Number(process.argv[3]))));module.exports={physicalInitialLayers};