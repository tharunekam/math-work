"use strict";
function replay(){
 const grid=Array.from({length:9},(_,i)=>[i%3-1,Math.floor(i/3)-1]);
 let sets=0,edgeChecks=0,fiberChecks=0,modChecks=0,rareChecks=0;
 for(let mask=0;mask<512;mask++){
  const P=grid.filter((_,i)=>mask>>i&1),n=P.length;
  const ordered=new Map(),unordered=new Map(),mods=[101,103,107].map(()=>new Map());
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   const d=(P[i][0]-P[j][0])**2+(P[i][1]-P[j][1])**2;
   if(i===j){if(d!==0)throw Error("diagonal");continue;}
   if(d<=0)throw Error("noninjective");
   ordered.set(d,(ordered.get(d)||0)+1);if(i<j)unordered.set(d,(unordered.get(d)||0)+1);
   [101,103,107].forEach((p,k)=>{const a=((P[i][0]-P[j][0])%p+p)%p,b=((P[i][1]-P[j][1])%p+p)%p;
      const z=(a*a+b*b)%p;if(z!==d)throw Error("modular discrepancy");mods[k].set(z,(mods[k].get(z)||0)+1);modChecks++;});edgeChecks++;
  }
  for(const [d,c] of ordered){
   if(c!==2*unordered.get(d)||c<2)throw Error("fiber count");
   if((c<=2*n)!==(Math.floor(c/2)>=1&&Math.floor(c/2)<=n))throw Error("threshold");
   fiberChecks++;
  }
  const count=[...ordered.values()].filter(c=>c<=2*n).length;
  const canonical=[...unordered.values()].filter(c=>1<=c&&c<=n).length;
  if(count!==canonical)throw Error("canonical discrepancy");
  for(const m of mods){if([...m.values()].filter(c=>c<=2*n).length!==canonical)throw Error("modular rarity");rareChecks++;}
  sets++;
 }
 return {sets,edgeChecks,fiberChecks,modChecks,rareChecks,failures:0,scope:"Exact integer grid subsets only; not Lean kernel certification."};
}
console.log(JSON.stringify(replay(),null,2));
