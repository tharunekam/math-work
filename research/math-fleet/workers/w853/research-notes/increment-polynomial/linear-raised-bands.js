"use strict";
// Enumerate the two-site compression with every cumulative tier through three raises.
function localProfile(p,q,pairs,sorted,B) {
  const {rad,places,levels}=B,slots=p+q,answer=Array.from({length:3},()=>new Float64Array(rad**levels));
  const pp=pairs.map(([a,b])=>sorted?[Math.max(a,b),Math.min(a,b)]:[a,b]);
  let raw=new Float64Array(rad**levels); 
  function addColors(i,axes,key,target) {
    if(i===slots){target[key]++;return;}
    const value=pp[i][axes[i]];
    for(let color=0;color<value;color++)addColors(i+1,axes,key+places[color],target);
  }
  const axis=k=>k===0?[[]]:k===1?[[0],[1]]:[[0,1],[1,0]];
  for(const a of axis(p))for(const b of axis(q)){
    const choices=a.concat(b),count=Number(choices.includes(0))+Number(choices.includes(1));
    raw.fill(0);addColors(0,choices,0,raw);
    for(let t=0;t<=count;t++)for(let k=0;k<raw.length;k++)answer[t][k]+=raw[k];
  }
  return answer;
}
function verify() {
 const B={rad:5,levels:3,places:[1,5,25]};let assignments=0,comparisons=0;
 for(let p=0;p<=2;p++)for(let q=0;q<=2;q++) {
   const rows=[],count=16**(p+q);
   for(let tuple=0;tuple<count;tuple++) {
     let code=tuple;rows.length=0;
     for(let s=0;s<p+q;s++){const pair=code%16;rows.push([pair%4,Math.floor(pair/4)]);code=Math.floor(code/16);}
     const before=localProfile(p,q,rows,false,B),after=localProfile(p,q,rows,true,B);assignments++;
     for(let j=0;j<3;j++)for(let h=0;h<before[j].length;h++){
       comparisons++;if(before[j][h]<after[j][h])throw Error(JSON.stringify({p,q,rows,j,h}));
     }
   }
 }
 let privateBudgets=0;
 for(let K=1;K<=300;K++)for(let h=1;h<=K;h++){
   const n=10*K;const remaining=n-K+1-2*(4*K-2*h);
   if(remaining-h+1<K)throw Error("private matching budget");
   privateBudgets++;
 }
 return {model:"two-site directed matching upper tails",cumulativeLevels:3,assignments,coefficientComparisons:comparisons,testedThresholds:[0,1,2],privateBudgets};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
