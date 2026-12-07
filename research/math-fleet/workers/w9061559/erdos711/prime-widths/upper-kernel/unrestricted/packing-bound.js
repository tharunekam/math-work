// node packing-bound.js
const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59];
const rows=primes.map(p=>({p,h:Math.floor(111/p)}));
function top(steps,count){return steps.slice(0,count).reduce((a,b)=>a+b,0);}
const bySize=Array.from({length:18},()=>({families:0,bound:0,witness:[]}));
for(let mask=1;mask<2**rows.length;mask++){
  const family=rows.filter((_,i)=>(mask&(1<<i))!==0),k=family.length;
  if(family.some(({h})=>h>=k))continue;
  // Two occupied sites cannot belong to two different rows at modulus > 220.
  // Any subfamily's union is at least its total length minus its number of pairs.
  const lengths=family.map(r=>r.h).sort((a,b)=>b-a);
  let prefixSum=0, excluded=false;
  for(let l=1;l<=lengths.length;l++){
    prefixSum+=lengths[l-1];
    if(prefixSum-l*(l-1)/2>=k)excluded=true;
  }
  if(excluded)continue;
  const capacity=(k-1)*(k-2)/2;
  if(lengths.reduce((sum,h)=>sum+h*(h-1)/2,0)>capacity)continue;
  const steps=family.flatMap(({p,h})=>Array(h-1).fill(p)).sort((a,b)=>b-a);
  let bound=top(steps,k-1);
  for(const {p,h} of family){
    const others=steps.filter(v=>v!==p);
    bound=Math.min(bound,(h-1)*p + top(others,k-h));
  }
  const result=bySize[k];result.families++;
  if(bound>result.bound){result.bound=bound;result.witness=family.map(r=>r.p);}
}
console.log(JSON.stringify(bySize,null,2));
