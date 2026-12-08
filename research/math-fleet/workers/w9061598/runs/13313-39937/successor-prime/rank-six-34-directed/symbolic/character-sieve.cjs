"use strict";
function makeCharacterSieve(C,firstPrimes,secondPrimes,otherGroups){
 const stride=39936,offset=13313,allowed=new Map();
 for(const p of [...firstPrimes,...secondPrimes,...otherGroups.flat()]){
  if(stride%p===0||C%BigInt(p)===0n)throw Error("character modulus must be a coprime odd prime");
  const sq=new Uint8Array(p);for(let x=1;x<p;x++)sq[x*x%p]=1;
  const want=sq[Number(C%BigInt(p))],s=new Uint8Array(p);for(let k=0;k<p;k++){const u=(stride*k+offset)%p;s[k]=u!==0&&sq[u]===want?1:0;}allowed.set(p,s);
 }
 function wheel(ps){let mod=1,old=new Uint32Array([0]);for(const p of ps){const yes=allowed.get(p),lifts=Array.from({length:p},(_,i)=>Array.from({length:p},(_,j)=>j).filter(j=>yes[(i+(mod%p)*j)%p])),n=(p-1)/2;
  if(mod*p>=2**32||lifts.some(z=>z.length!==n))throw Error("wheel exceeds 32 bits");
  const next=new Uint32Array(old.length*n);let pos=0;for(const x of old)for(const j of lifts[x%p])next[pos++]=x+mod*j;mod*=p;old=next;
 }return {mod,old};}
 function inverse(a,m){let u=0n,v=1n,x=BigInt(m),y=BigInt(a);while(y){const q=x/y;[x,y]=[y,x-q*y];[u,v]=[v,u-q*v]}if(x!==1n)throw Error("wheel periods are not coprime");return Number((u%BigInt(m)+BigInt(m))%BigInt(m));}
 function lower(array,value){let l=0,r=array.length;while(l<r){const mid=l+Math.floor((r-l)/2);if(array[mid]<value)l=mid+1;else r=mid;}return l;}
 const one=wheel(firstPrimes),two=wheel(secondPrimes),A=one.old.sort(),B=two.old,ma=one.mod,mb=two.mod,startInv=inverse(ma,mb),highInv=(65536*startInv)%mb;
 function scaled(x){return ((x%65536)*startInv+Math.floor(x/65536)*highInv)%mb;}
 for(let k=0;k<B.length;k++)B[k]=scaled(B[k]);B.sort();
 const extra=otherGroups.map(ps=>{const m=ps.reduce((a,b)=>a*b,1);if(m>2**24)throw Error("oversize final filter");const s=new Uint8Array(m);for(let i=0;i<m;i++)s[i]=ps.every(p=>allowed.get(p)[i%p])?1:0;return s;});
 function scan(firstA,lastA,firstK,lastK){
  if(firstA<0||firstA>=lastA||lastA>A.length||firstK<0||firstK>lastK||!Number.isSafeInteger(lastK+ma)||!Number.isInteger(firstK))throw Error("bad scan range");
  const rec={firstA,lastA,firstK,lastK,wheelClasses:[A.length,B.length],wheelPeriods:[ma,mb],merged:0,after:extra.map(()=>0),divisions:0,divisors:[]};
  for(let slot=firstA;slot<lastA;slot++){const a=A[slot],lo=Math.ceil((firstK-a)/ma),hi=Math.floor((lastK-a)/ma);
   if(hi<lo)continue;if(hi-lo>=mb)throw Error("CRT interval needs more than one wrap");
   const delta=scaled(a),left=lo+delta,right=hi+delta,initial=Math.floor(left/mb)*mb;
   for(let shift=initial;shift<=right;shift+=mb){const l=lower(B,Math.max(0,left-shift)),r=lower(B,Math.min(mb,right-shift+1));rec.merged+=r-l;
    for(let ix=l;ix<r;ix++){const t=B[ix]+shift-delta,k=a+ma*t;if(k<firstK||k>lastK||!Number.isSafeInteger(k))throw Error("CRT endpoint");
     let valid=true;for(let j=0;j<extra.length;j++){const mask=extra[j];if(!mask[k%mask.length]){valid=false;break}rec.after[j]++;}if(!valid)continue;
     rec.divisions++;const value=39936n*BigInt(k)+13313n;if(C%value===0n)rec.divisors.push({k,r:String(value)});
    }
   }
  }
  return rec;
 }
 return {scan,allowed,classes:A.length,periods:[ma,mb]};
}
module.exports={makeCharacterSieve};
