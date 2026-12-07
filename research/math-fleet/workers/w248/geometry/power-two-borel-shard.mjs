import {finiteDirections} from "./borel-chart-kernel.mjs";
function oneResidueShard(n,M,index,count,context){
 if(n<4||(n&(n-1))!==0)throw Error("the bit-mask kernel requires a power of two");
 const {g,query}=context,seen=new Set,units=g.canonical,mask=n-1,pure=Array(n).fill(-1),rotated=Array(n).fill(-1),
  hist=Array(M+1).fill(0),keys=[],orbitList=[];
 let charts=0,orbits=0,pairs=0,covered=0;
 const id=(a,b,c,d)=>((a*n+b)*n+c)*n+d,key=(a,b,c,d)=>Math.min(id(a,b,c,d),id((-a)&mask,(-b)&mask,(-c)&mask,(-d)&mask));
 for(const A of finiteDirections(g)){
  const [a,b,c,d]=A,first=g.index[a*n+c],second=g.index[a*n+((-c)&mask)];
  if(seen.has(first))continue;if(seen.has(second))throw Error("overlap");seen.add(first);seen.add(second);
  if(orbits++%count!==index)continue;const orbit=first===second?1:2;covered+=orbit;charts++;
  const z=query(A);pairs+=z.pairs;let missingOnChart=0,i=0;
  for(const u of units){const v=a*g.inverse[u]&mask,w=c*g.inverse[u]&mask;
   for(let k=0;k<n;k++,i++){const h=z.out[i];if(h<=M)hist[h]+=orbit;else{
    const y=(a*k+b*u)&mask,t=(c*k+d*u)&mask;keys.push(key(v,y,w,t));
    if(orbit===2)keys.push(key(v,(-y)&mask,(-w)&mask,t));missingOnChart++;
   }}
  }
  orbitList.push([a,c,orbit,z.pairs,missingOnChart]);
  if(a===1&&b===0&&c===0&&d===1)for(let k=0;k<n;k++)if(z.out[k]<=M)pure[k]=z.out[k];
  if(a===0&&b===n-1&&c===1&&d===0)for(let k=0;k<n;k++)if(z.out[k]<=M)rotated[k]=z.out[k];
 }
 const missing=keys.length,total=covered*units.length*n;
 if(hist.reduce((a,b)=>a+b,0)+missing!==total)throw Error("bad partition");keys.sort((a,b)=>a-b);
 const bytes=[];let prev=0;for(const k of keys){let delta=k-prev;if(delta<=0)throw Error("duplicate tail key");prev=k;
  while(delta>=128){bytes.push(128+delta%128);delta=Math.floor(delta/128);}bytes.push(delta);
 }
 const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let encoded="";
 for(let i=0;i<bytes.length;i+=3){const a=bytes[i],b=bytes[i+1]??0,c=bytes[i+2]??0;
  encoded+=abc[a>>2]+abc[((a&3)<<4)|(b>>4)]+(i+1<bytes.length?abc[((b&15)<<2)|(c>>6)]:"=")+(i+2<bytes.length?abc[c&63]:"=");
 }
 return {n,M,index,shards:count,allDirections:seen.size,coveredDirections:covered,allOrbits:orbits,charts,pairs,missing,total,hist,pure,rotated,orbits:orbitList,
  tail_encoding:"sorted canonical four-coordinate base-n keys; positive unsigned little-endian 7-bit varint deltas; base64",tail:encoded};
}
export {oneResidueShard};
