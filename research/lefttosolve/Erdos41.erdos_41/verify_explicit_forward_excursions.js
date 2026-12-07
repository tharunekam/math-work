"use strict";
// Node 18+. Check each indexing, overlap, constant, and endpoint constraint
// in the explicit finite forward excursion argument.
function demand(x,m){if(!x)throw Error(m);}
function roles(){
  let scales=0,pairs=0,rangeEntries=0,endpointLinks=0;
  for(let P=4;P<=1024;P*=4){
    const tally=new Map(),role=new Map();
    function mark(n,tag){
      if(role.has(n))demand(role.get(n)===tag,"role overlap");role.set(n,tag);
      tally.set(n,1+(tally.get(n)||0));
    }
    for(let i=P;i<5*P/4;++i)for(let j=3*P/2;j<7*P/4;++j){
      const k=i+j-1;mark(i,0);mark(j,1);mark(k,2);
      demand(k>=j+1&&i+1<=3*P&&j+1<=3*P&&k+1<=3*P,"cell endpoints");
      demand((i+1)+(j+1)-k===3,"strict upper signed bound");++pairs;
    }
    const incidence=new Map();
    for(const [k,n] of tally){
      demand(n<=P/4,"affected cell products");++rangeEntries;
      for(const t of [k,k+1]){
        incidence.set(t,1+(incidence.get(t)||0));++endpointLinks;
      }
    }
    demand([...incidence.values()].every(v=>v<=2),"endpoint witness reuse");++scales;
  }
  return {scales,pairs,roleIndices:rangeEntries,endpointLinks};
}
function masks(){
  let scaleTests=0,maskTests=0,extra=0;
  for(const P of [4,16]){
    const edges=[];for(let i=P;i<5*P/4;++i)for(let j=3*P/2;j<7*P/4;++j)edges.push([i,j,i+j-1]);
    const v=[...new Set(edges.flat())].sort((a,b)=>a-b);
    const total=2**v.length; ++scaleTests;
    for(let m=0;m<total;++m){
      const light=new Set(v.filter((_,k)=>m&2**k));
      const hit=edges.filter(e=>e.some(i=>light.has(i))).length;
      demand(hit<=light.size*P/4,"light cells cover few boxes");
      if(hit>P*P/32){demand(light.size>P/8,"many light cells");++extra;}
      ++maskTests;
    }
  }
  return {scaleTests,allMasks:maskTests,moreThanHalfLight:extra};
}
function constants(){
  // 3^(1/3)<3/2 and 3^(2/3)<9/4 give
  // 1/(3*3^(2/3))-2*3^(1/3)/100>4/27-3/100>1/10.
  demand(3*8<27&&400-81>270,"exact endpoint moment constants");
  demand(2*16*1000===32000&&6*32000===192000,"scale budget constant");
  let integerCellEndpoints=0;
  for(let T=1;T<=40;++T)for(let i=4;i<=8;++i)for(let j=9;j<=14;++j){
    const k=i+j-1;
    const lo=i*T+1+j*T+1-(k+1)*T,hi=(i+1)*T+(j+1)*T-(k*T+1);
    demand(lo===2&&hi===3*T-1&&k>j&&k>i,"integer signed endpoints");
    ++integerCellEndpoints;
  }
  return {integerCellEndpoints};
}
function run(){return {...roles(),...masks(),...constants()};}
console.log(JSON.stringify(run(),null,2));
