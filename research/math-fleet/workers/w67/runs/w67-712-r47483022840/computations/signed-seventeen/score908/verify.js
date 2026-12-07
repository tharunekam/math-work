'use strict';
const records=[];for(let E=0;E<=405;E++)for(let A=0;A<=136;A++){if(2*E+5*A>1312||E===405&&A>96)continue;records.push([E,A]);}
function best(a,b){const val=Math.max(...records.map(([E,A])=>a*E+b*A));return {value:val,pairs:records.filter(([E,A])=>a*E+b*A===val)};}
const hist=[];for(let h3=0;h3<=1;h3++)for(let h4=0;h4<=4;h4++)for(let h7=0;h7<=4;h7++)for(let h8=0;h8<=1;h8++){const k=3*h3+h4+h7+3*h8;if(k>4)continue;const h6=15+2*h3+h4-2*h7-3*h8,h5=17-h3-h4-h7-h8-h6;if(Math.min(h5,h6)<0)continue;hist.push({k,H:31-k,counts:[h3,h4,h5,h6,h7,h8]});}hist.sort((a,b)=>a.k-b.k);
let marks=0,bestGap=Infinity;for(const {k,counts} of hist)for(let d=3;d<=8;d++){if(!counts[d-3])continue;marks++;const old=counts.flatMap((x,i)=>Array(x-+(i+3===d)).fill(i+3)).sort((a,b)=>b-a),p=81-d;
 const incoming=old.slice(0,8-d).reduce((a,d)=>a+d-1,0);const lo=120-d*(d-1)/2-incoming-p,hi=p-62-k;if(lo<=hi)throw Error('possible E485 clone');bestGap=Math.min(bestGap,lo-hi);}
const q=best(2,1);if(q.value!==908||JSON.stringify(q.pairs)!=='[[404,100]]'||hist.length!==14)throw Error('equality');console.log(JSON.stringify({score:q,edgePlusArc:best(1,1),edgePlusTwoArcs:best(1,2),histograms:hist,markedRows:marks,minimumCloneContradictionGap:bestGap},null,2));
