const fs=require('node:fs');
function maskReplay(data,coded){
 const check=(v,s)=>{if(!v)throw Error(s)},prod=(ts,h)=>ts.reduce(([x,y],z,j)=>{let u=BigInt(z)*(h>>j&1?-1n:1n);return [x-y*u,y+x*u]},[1n,0n]),mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],sub=([a,b],[c,d])=>[a-c,b-d];
 const result=[];
 for(const c of data.filter(x=>x.common).concat(coded.map(x=>({...x,common:true,coded:true})))){
  const t=2**c.b,H=Array.from({length:t},(_,h)=>prod(c.T,h)),P=[],Z=[];
  for(let h=0;h<t;h++){P.push(mul(H[h],H[0]));for(let k=1;k<t;k++)Z.push(mul(H[h],sub(H[k],H[0])))}
  const N=([x,y],[u,v])=>(x+u)**2n+(y+v)**2n;
  let maxTargetToTarget=0,maxTargetToPin=0,maxPinToPin=0,maxTargetAll=0,minTargetLabels=Infinity,pairs=0,crossCategoryOverlaps=0;
  for(const a of Z){const m=new Map(),q=new Map();for(const x of Z){let d=N(a,x);m.set(d,(m.get(d)||0)+1);pairs++}for(const x of P){let d=N(a,x);q.set(d,(q.get(d)||0)+1);pairs++}for(const v of m.values())maxTargetToTarget=Math.max(maxTargetToTarget,v);for(const v of q.values())maxTargetToPin=Math.max(maxTargetToPin,v);for(const [d,v] of m){if(q.has(d))crossCategoryOverlaps++;maxTargetAll=Math.max(maxTargetAll,v+(q.get(d)||0))}for(const [d,v] of q)maxTargetAll=Math.max(maxTargetAll,v+(m.get(d)||0));minTargetLabels=Math.min(minTargetLabels,new Set([...m.keys(),...q.keys()]).size)}
  for(const a of P){const m=new Map();for(const x of P){let d=N(a,x);m.set(d,(m.get(d)||0)+1);pairs++}for(const v of m.values())maxPinToPin=Math.max(maxPinToPin,v)}
  check(maxTargetToTarget<=2&&maxTargetToPin===1&&maxPinToPin<=2&&maxTargetAll<=2&&crossCategoryOverlaps===0,"arbitrary-mask bound");
  result.push({b:c.b,coded:!!c.coded,n:t*t,maxTargetToTarget,maxTargetToPin,maxPinToPin,maxTargetAll,minTargetLabels,crossCategoryOverlaps,pairs});
 }
 return result;
}
console.log(JSON.stringify(maskReplay(JSON.parse(fs.readFileSync('coupled-chords.json','utf8')),JSON.parse(fs.readFileSync('coded-chords.json','utf8'))),null,2));
