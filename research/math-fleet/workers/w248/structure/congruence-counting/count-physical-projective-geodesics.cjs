'use strict';
function midpointDistances(n,cap,targets){
 if(n<3||n>5000||cap<2||cap>61||!Number.isInteger(n)||!Number.isInteger(cap))throw Error('unsupported modulus or depth');
 const K=Math.ceil(cap/2),mod=x=>(x%n+n)%n,neg=x=>x?n-x:0;
 function key(a,b,c,d){const p=((a*n+b)*n+c)*n+d,q=((neg(a)*n+neg(b))*n+neg(c))*n+neg(d);return Math.min(p,q);}
 let u=0,v=1;for(let i=0;i<K+4;i++)[u,v]=[v,u+v];const total=2*u-6;
 let size=16;while(size*0.72<total)size*=2;
 const keys=new Float64Array(size),dist=new Uint8Array(size),mask=size-1;
 function slot(k){let z=(k>>>0)^Math.imul(Math.floor(k/4294967296),0x9e3779b1);z=Math.imul(z^(z>>>16),0x85ebca6b);z=Math.imul(z^(z>>>13),0xc2b2ae35);let i=(z^(z>>>16))&mask;while(keys[i]&&keys[i]!==k)i=(i+1)&mask;return i;}
 let enumerated=0,distinct=0;
 function add(a,b,c,d,h){if(h>K)return;enumerated++;const k=key(mod(a),mod(b),mod(c),mod(d)),i=slot(k);if(!keys[i]){keys[i]=k;dist[i]=h;distinct++;}else if(h<dist[i])dist[i]=h;}
 function walk(a,b,c,d,h,s){
  if(h>=K)return;const f=b+s*a,g=d+s*c;add(a,f,c,g,h+1);add(f,-a,g,-c,h+2);
  walk(a,f,c,g,h+1,s);if(h+2>K)return;
  const j=-a+s*f,l=-c+s*g;add(j,-f,l,-g,h+2);add(f,j,g,l,h+3);
  walk(j,-f,l,-g,h+2,-s);
 }
 add(1,0,0,1,0);add(0,-1,1,0,1);walk(1,0,0,1,0,1);walk(1,0,0,1,0,-1);
 if(enumerated!==total)throw Error('integral coverage');const out=[];
 function unkey(k){let t=k;const d=t%n;t=Math.floor(t/n);const c=t%n;t=Math.floor(t/n);return [Math.floor(t/n),t%n,c,d];}
 const letters=[[0,-1,1,0],[1,1,0,1],[1,-1,0,1]],names=["S","T","t"],negatives=[[0,1,-1,0],[1,-1,0,1],[1,1,0,1]];
 function times([a,b,c,d],[e,f,g,h]){return [mod(a*e+b*g),mod(a*f+b*h),mod(c*e+d*g),mod(c*f+d*h)];}
 const cache=new Map();
 function wordCount(k){if(cache.has(k))return cache.get(k);const i=slot(k);if(!keys[i])throw Error('count outside halfball');const h=dist[i];if(!h)return 1n;
  const M=unkey(k);let w=0n;for(let j=0;j<3;j++){const x=times(M,negatives[j]),p=key(...x),s=slot(p);if(keys[s]&&dist[s]===h-1)w+=(j===0?2n:1n)*wordCount(p);}cache.set(k,w);return w;}
 function shortest(M){const k=key(...M),i=slot(k);if(!keys[i])throw Error("missing half");let w="";for(let d=dist[i];d;d--){let step=-1;for(let j=0;j<3;j++){const P=times(M,negatives[j]),k=key(...P),t=slot(k);if(keys[t]&&dist[t]===d-1){M=P;step=j;break;}}if(step<0)throw Error("missing shortest predecessor");w=names[step]+w;}return w;}

 for(const raw of targets){const t=raw.map(mod),[e,f,g,h]=t;if(mod(e*h-f*g)!==1)throw Error('determinant');let best=cap+1,cuts=0,w=null;
  for(let i=0;i<size;i++){if(!keys[i])continue;let u=keys[i];const d=u%n;u=Math.floor(u/n);const c=u%n;u=Math.floor(u/n);const b=u%n,a=Math.floor(u/n);
   const y=key(mod(d*e-b*g),mod(d*f-b*h),mod(a*g-c*e),mod(a*h-c*f));const s=slot(y);if(!keys[s])continue;const l=dist[i]+dist[s];if(l>cap)continue;
   if(l<best){best=l;cuts=0;w=[a,b,c,d];}if(l===best)cuts++;
  }let spelling=null;if(w){const [a,b,c,d]=w,y=times([d,-b,-c,a],t);spelling=shortest(w)+shortest(y);const end=[...spelling].reduce((v,x)=>times(v,letters[names.indexOf(x)]),[1,0,0,1]);if(key(...end)!==key(...t)||spelling.length!==best)throw Error("wrong projective spelling");}
  let balancedCuts=0,weighted=0n;if(w)for(let i=0;i<size;i++){if(!keys[i]||dist[i]!==Math.floor(best/2))continue;const [a,b,c,d]=unkey(keys[i]),y=key(...times([d,-b,-c,a],t)),s=slot(y);if(keys[s]&&dist[s]===Math.ceil(best/2)){balancedCuts++;weighted+=wordCount(keys[i])*wordCount(y);}}
  const pure=t[2]===0&&t[0]===t[3]&&(t[0]===1||t[0]===n-1);
  if(!pure&&weighted%2n!==0n)throw Error('central sign balance');out.push({matrix:t,distance:best>cap?null:best,shortestCuts:cuts,balancedCuts,weightedProjectiveShortest:weighted.toString(),shortestPerSign:pure?null:(weighted/2n).toString(),witnessLeft:w,spelling});
 }
 return {n,cap,halfRadius:K,integralHalfBall:total,physicalHalfBall:distinct,results:out};
}
if(require.main===module)console.log(JSON.stringify(midpointDistances(Number(process.argv[2]),Number(process.argv[3]),JSON.parse(process.argv[4]))));module.exports={midpointDistances};
