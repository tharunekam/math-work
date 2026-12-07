function checkExamples(){
 const rows=[]; let C=1;
 for(const [i,p] of [3,5,7,11,13,17].entries()){
  C*=p; const h=2*C+1,n=h+1; let collisions=0,frequent=0,spokes=0;
  for(let x=0;x<=C;x++){
   const s=x*x+C,d=Math.floor(Math.sqrt(s)),m=x===0?1:2;
   if(!(d*d<=s && s<(d+1)*(d+1)))throw Error("inexact integer square-root");
   if(d*d===s && d<h){++collisions;if(h-d+m>n)++frequent}else if(m>n)++frequent;
   spokes+=m;
  }
  const total=h*(h-1)/2+spokes, distinct=h-1+C+1-collisions;
  if(total!==n*(n-1)/2||frequent||collisions!==2**i||distinct!==3*C+1-collisions)throw Error("incorrect spectrum");
  if(C<=105){
   const all=new Map();
   for(let j=1;j<n;++j)for(let k=0;k<j;++k){
    const s=j===h?(k-C)**2+C:(j-k)**2;
    all.set(s,(all.get(s)||0)+1);
   }
   if(all.size!==distinct||[...all.values()].some(v=>v>n))throw Error("raw spectrum");
   for(const [s,m] of all){
    const d=Math.floor(Math.sqrt(s)),x=s>=C?Math.floor(Math.sqrt(s-C)):-1;
    const k=(d*d===s&&d<h?h-d:0)+(x>=0&&x<=C&&x*x===s-C?(x===0?1:2):0);
    if(k!==m)throw Error("raw multiplicity");
   }
  }
  rows.push({j:i+1,C,h,n,all_pairs:total,distinct,rare:distinct,old_spoke_collisions:collisions,full_unordered_edge_replay:C<=105});
 }
 return {arithmetic:"exact integers below 2^53 with checked square-root bounds",rows};
}
console.log(JSON.stringify(checkExamples(),null,2));
