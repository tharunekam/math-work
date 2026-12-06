function checkSaturation(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const choose=(xs,k)=>k===0?[[]]:xs.flatMap((x,i)=>choose(xs.slice(i+1),k-1).map(y=>[x,...y]));
 const groups=[]; let partitions=0, feasible=0, charts=0, certificates=0, rowChecks=0;
 const cycles=(g)=>{
  const es=choose(g,2);let ans=[];
  for(let mask=0;mask<(1<<es.length);mask++){
   let sel=es.filter((_,i)=>mask&(1<<i));
   if(g.every(v=>sel.filter(e=>e.includes(v)).length===2))ans.push(sel);
  }return ans;
 };
 const boundary=(C,R)=>{if(R.length+1!==C.length)return 0;let i=C.findIndex(x=>!R.includes(x));if(i<0||!R.every(x=>C.includes(x)))return 0;return i%2?-1:1};
 const visit=(v)=>{
  if(v===8){
   partitions++;if(groups.some(g=>g.length<3))return;
   const cs=groups.map(cycles);if(cs.some(c=>!c.length))return;
   feasible++;assert(groups.length===2&&groups.every(g=>g.length===4),"label partition");
   for(const ca of cs[0])for(const cb of cs[1]){
    charts++;
    for(let m=4;m<=6;m++)for(const I of choose(Array.from({length:m},(_,i)=>i),4))for(let gap=0;gap<=m;gap++){
     const F=Array.from({length:m},(_,i)=>2*i+2), x=2*gap+1,y=2*m+3;
     const sort=a=>a.slice().sort((a,b)=>a-b);
     const U=sort([...F,x]);
     const C=[F,...I.map(i=>sort([...F.filter((_,j)=>j!==i),x]))];
     const coeff=C.map(c=>{let i=U.findIndex(z=>!c.includes(z));return i%2?-1:1});
     const rows=[...I.map(i=>F.filter((_,j)=>j!==i)),...ca.map(e=>sort([...F.filter((_,j)=>!e.some(v=>I[Math.floor(v/2)]===j)),x])),...cb.map(e=>sort([...F.filter((_,j)=>!e.some(v=>I[Math.floor(v/2)]===j)),y]))];
     assert(new Set(rows.map(r=>r.join(","))).size===12,"distinct rows");
     for(const R of rows){assert(C.reduce((s,c,i)=>s+coeff[i]*boundary(c,R),0)===0,"oriented cancellation");rowChecks++;}
     certificates++;
    }
   }return;
  }
  for(const g of groups)if(g.length<4&&!g.some(w=>Math.floor(w/2)===Math.floor(v/2))){g.push(v);visit(v+1);g.pop();}
  groups.push([v]);visit(v+1);groups.pop();
 };
 visit(0);
 assert(feasible===8&&charts===72,"normalized chart totals");
 return {partitions,feasible,charts,certificates,rowChecks,status:"passed"};
}
console.log(JSON.stringify(checkSaturation()));
