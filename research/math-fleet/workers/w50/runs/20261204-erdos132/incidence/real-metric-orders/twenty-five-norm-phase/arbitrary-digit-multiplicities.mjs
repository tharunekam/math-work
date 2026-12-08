// Digit multiplicities with no assumptions on the occupied support apart from its size.
const sharpUnit=[0,0,1,3,5,7,9,12,14,18,20,23,27,30,33,37,41,43,46,50,54,57];
function unit(m,sharp){
 if(sharp&&m<sharpUnit.length)return sharpUnit[m];
 let best=0;
 for(let e=0;e<=m*(m-1)/2;e++){
  const a=Math.floor(2*e/m),b=2*e-a*m;
  const forks=((m-b)*a*(a-1)+b*a*(a+1))/2;
  if(forks<=m*(m-1))best=e;
 }
 return best;
}
const distinct=m=>m<=3?1:m<=5?2:m<=7?3:m<=9?4:m<=12?5:m<=13?6:7;
const results=[];
for(let t=3;t<=26;t++){
 const row={t,modes:[]};
 for(const sharp of [false,true]){
  const supports=Array.from({length:26},(_,s)=>({s,partitions:0,remaining:0,example:null}));
  function visit(shape,min,left){
   if(left){for(let e=min;e<=left;e++)visit([...shape,e+1],e,left-e);return;}
   if(shape.every(m=>m===2))return;
   const E=shape.reduce((z,m)=>z+m*(m-1)/2,0),U=shape.reduce((z,m)=>z+unit(m,sharp),0),d=distinct(Math.max(...shape));
   for(let s=Math.max(2,shape.length);s<=25;s++){
    const r=supports[s],n=s+t;r.partitions++;
    if(U<=n || E<1+(d-1)*(n+1) || shape.some(m=>m>=5&&m<=10&&m+U-unit(m,sharp)<=n))continue;
    r.remaining++;if(!r.example)r.example=shape;
   }
  }
  visit([],1,t);
  const uncovered=supports.filter(r=>r.remaining);
  row.modes.push({sharpUnit:sharp,lastUnsettled:uncovered.length?uncovered.at(-1).s:0,
   unresolvedAt25:supports[25].remaining,exampleAt25:supports[25].example});
 }results.push(row);
}
console.log(JSON.stringify(results,null,2));
