// Upper bound on the size of a cap extending S. Eligible contains only
// projective points outside S that are individually compatible with S.
export function capCoverCertificate(n,add,sub,rep,S,eligible,target=112,details=false){
 const free=[],mask=eligible;let tail=mask,off=0;
 while(tail){let bits=Number(tail&0xffffffffn)>>>0;while(bits){const one=(bits&-bits)>>>0,k=31-Math.clz32(one);free.push(off+k);bits=(bits^one)>>>0;}off+=32;tail>>=32n;}
 let upper=S.length+free.length;const witnesses=details?[]:null;
 if(upper<target)return {excluded:true,upper,witnesses};
 if(free.length>=4*(target-S.length))return {excluded:false,upper,witnesses};
 const live=new Uint8Array(n);for(const x of free)live[x]=1;
 function take(xs,min,pivots){let count=0;for(const x of xs)count+=live[x];if(count<min)return false;
  if(details)witnesses.push({short_pivots:pivots.slice(),alternatives:xs.filter(x=>live[x])});for(const x of xs)live[x]=0;upper-=count-1;return upper<target;
 }
 // An unordered short triangle is linearly independent in its vector span.
 // Its four remaining quadrangle completions choose the signs of two coordinates.
 const quads=[];for(let i=2;i<S.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
  const a=S[i],b=S[j],c=S[k],x=add(a,b),y=sub(a,b),v=[rep[add(x,c)],rep[sub(x,c)],rep[add(y,c)],rep[sub(y,c)]];
  if(v.reduce((m,p)=>m+live[p],0)<3)continue;quads.push([v,[a,b,c]]);
  if(take(v,4,[a,b,c]))return {excluded:true,upper,witnesses};
 }
 for(const [v,pivots]of quads)if(take(v,3,pivots))return {excluded:true,upper,witnesses};
 // Four points lie on an order-three projective line. With one incumbent
 // short, at most one of its other three directions can join the final cap.
 for(const limit of [3,2])for(const p of S)for(const x of free)if(live[x]){
  const options=[x,rep[add(x,p)],rep[sub(x,p)]];if(take(options,limit,[p]))return {excluded:true,upper,witnesses};
 }
 return {excluded:upper<target,upper,witnesses};
}
