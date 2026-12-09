'use strict';
// Pairwise independent edges whose endpoints induce no additional diameter.
function largestInducedMatching(edges){
 const keys=new Set(edges.map(e=>e.join(',')));let best=[];
 function visit(i,chosen){
  if(chosen.length>best.length)best=chosen.slice();
  for(let j=i;j<edges.length;j++){
   const e=edges[j];if(chosen.every(z=>e.every(v=>z.every(w=>v!==w&&!keys.has([Math.min(v,w),Math.max(v,w)].join(',')))))){
    chosen.push(e);visit(j+1,chosen);chosen.pop();
   }
  }
 }
 visit(0,[]);return best;
}
// ratio gives the strict upper bound D < (ratio[0]/ratio[1])*L7;
// step guarantees step*(D²-L7²)<L7² in the positive gap chart.
function bounds(edges){
 const matching=largestInducedMatching(edges),s=matching.length;if(s<2)throw Error('expected an induced matching');
 if(s>=5)return {matching,ratio:[20,19],step:9};
 if(s===4)return {matching,ratio:[13,12],step:5};
 if(s===3)return {matching,ratio:[22,19],step:2};
 const extra=matching.some(e=>edges.some(a=>!matching.includes(a)&&e.every(v=>a.every(w=>v!==w&&!edges.some(q=>q.includes(v)&&q.includes(w))))));
 return {matching,ratio:[99,70],step:extra?1:null};
}
module.exports={largestInducedMatching,bounds};
