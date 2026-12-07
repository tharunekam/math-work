"use strict";
function b3(a){
 const seen=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
   const v=a[i]+a[j]+a[k];if(seen.has(v))return false;seen.add(v);
 }return true;
}
function run(){
 let rows=0,outsiders=0,sharp=0,threeAnchors=0,restored=0,adjoiningTests=0;
 for(let mask=1;mask<(1<<14);mask++){
   const a=Array.from({length:14},(_,i)=>i).filter(i=>mask&(1<<i));
   if(!b3(a))continue;rows++;
   const gaps=new Set();for(const x of a)for(const y of a)if(x>y)gaps.add(x-y);
   const inA=new Set(a);
   for(let x=-15;x<=30;x++)if(!inA.has(x)){
     outsiders++;
     const hit=a.filter(b=>gaps.has(Math.abs(x-b)));
     if(hit.length>2)throw Error("three native anchor shifts for an outsider");
     if(hit.length===2)sharp++;
     for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let k=j+1;k<a.length;k++){
       threeAnchors++;
       if([a[i],a[j],a[k]].every(b=>gaps.has(Math.abs(x-b))))throw Error("unique carrier test");
     }
   }
   for(let sub=0;sub<(1<<a.length);sub++){
     const b=a.filter((_,i)=>sub&(1<<i));if(b.length<3)continue;
     const witnesses=new Set();
     for(let i=0;i<b.length;i++)for(let j=i+1;j<b.length;j++)
       for(let k=0;k<b.length;k++)for(let l=k+1;l<b.length;l++){
         if(i===k||i===l||j===k||j===l)continue;
         const d=Math.abs(b[i]+b[j]-b[k]-b[l]);if(d)witnesses.add(d);
       }
     for(let x=-15;x<=30;x++){
       const obstacles=b.map(v=>Math.abs(x-v)).filter(d=>!gaps.has(d)&&d>0);
       if(!obstacles.length||!obstacles.every(d=>witnesses.has(d)))continue;
       if(!inA.has(x)){
         adjoiningTests++;if(b3(b.concat(x)))throw Error("surviving four-site exclusion");restored++;
       }
     }
   }
 }
 if(!sharp||!threeAnchors||!adjoiningTests)throw Error("coverage");
 return {rows,outsiders,sharp,threeAnchors,restored,adjoiningTests};
}
console.log(JSON.stringify(run(),null,2));
