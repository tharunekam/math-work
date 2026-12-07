"use strict";
function build(n,K,fixed) {
 const forced=new Int16Array(n),inv=new Int16Array(n);for(const [d,j] of fixed){if(!d||!j||forced[d]||inv[j])throw Error('conflict');forced[d]=j;inv[j]=d;}
 let r=0;while((r+1)*(r+2)<=K)r++;if(2*r+1>30)throw Error('radius');
 let S=K+1,cur=[((1<<r)-1)*S];const layers=[];
 for(let i=1;i<n;i++){const mp=new Map(),next=[],es=[],off=[0],minCost=new Map();
  for(const key of cur){const energy=key%S,mask=(key-energy)/S;
   for(let j=Math.max(1,i-r);j<=Math.min(n-1,i+r);j++){if((forced[i]&&forced[i]!==j)||(inv[j]&&inv[j]!==i))continue;
    const bit=1<<(j-i+r);if(mask&bit)continue;const used=mask|bit;if(!(used&1))continue;
    const m=used>>1,e=energy+(j-i)**2;if(e>K)continue;
    let h=minCost.get(m);if(h===undefined){let d=i+1;h=0;for(let c=Math.max(1,i+1-r);c<=Math.min(n-1,i+r);c++)if(!(m&(1<<(c-i-1+r))))h+=(c-d++)**2;minCost.set(m,h);}
    if(e+h>K)continue;const to=m*S+e;let b=mp.get(to);if(b===undefined){mp.set(to,b=next.length);next.push(to);}es.push(b*n+j);
   }off.push(es.length);
  }layers.push({off:Int32Array.from(off),edges:Int32Array.from(es),count:next.length});cur=next;
 }return {n,K,layers,terminal:cur.map(k=>k%S)};
}
function minimize(g,cost,anchor=0,onlyL=null){const {n,layers,terminal}=g,prev=[];let cur=new Float64Array([anchor]);const inf=1e40;
 for(let h=0;h<layers.length;h++){const {off,edges,count}=layers[h],next=new Float64Array(count).fill(inf),par=new Int32Array(count),row=cost[h+1];for(let id=0;id<cur.length;id++){if(cur[id]===inf)continue;
  for(let e=off[id];e<off[id+1];e++){const packed=edges[e],j=packed%n,to=(packed-j)/n,z=cur[id]+row[j];if(z<next[to]){next[to]=z;par[to]=id*n+j;}}
 }prev.push(par);cur=next;}
 return terminal.flatMap((L,k)=>{if(onlyL!=null&&onlyL!==L)return [];const f=Array(n).fill(0);let b=k;for(let k=n-2;k>=0;k--){const v=prev[k][b];f[k+1]=v%n;b=(v-f[k+1])/n;}if(f.reduce((s,j,i)=>s+(j-i)**2,0)!==L||new Set(f).size!==n)throw Error('backtrack');return [{L,value:cur[k],f}];}).sort((a,b)=>a.L-b.L);
}
module.exports={build,minimize};