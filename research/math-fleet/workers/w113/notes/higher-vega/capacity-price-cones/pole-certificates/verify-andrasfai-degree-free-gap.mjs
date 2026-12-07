import {physicalAdj} from './verify-pole-physical-skeleton.mjs';

function checkDegreeFreeFormula(graph) {
  function product([a,b],[c,d]) { return [a*c,a*d+b*c,b*d]; }
  const density=product([10n,-3n],[10n,-3n]);
  const independence=product([10n,2n],[5n,-4n]).map(x=>2n*x);
  const difference=density.map((c,i)=>c-independence[i]);
  if(density.join()!=='100,-60,9'||difference.join()!=='0,0,25') throw Error('coefficient identity at denominator 5000');
  const embedded=new Set([0,1,3,4,6,8,9,10,11,12,13,14,15]),F3=[0,1,10,3,4,11,6,9];
  if(F3.some(v=>!embedded.has(v)))throw Error('incorrect F3 image');
  let F3edges=0;
  for(let i=0;i<8;i++)for(let j=0;j<i;j++)if(i-j>=3&&i-j<=5) {
    if(!((graph[F3[i]]>>F3[j])&1))throw Error('loss of a physical F3 edge');
    F3edges++;
  }
  let edgeChecks=0;
  for(let index=2;index<=128;index++) {
    const n=3*index-1,next=n-3,gaps=new Set([0,index-1,2*index-1]),image=new Array(n);
    let count=0;
    for(let i=0;i<n;i++) {
      image[i]=count%next;
      if(!gaps.has(i))count++;
    }
    if(count!==next)throw Error('fold length');
    for(let i=1;i<n;i++)for(let j=1;j<i;j++)if(i-j>=index && i-j<=2*index-1) {
      const distance=Math.abs(image[i]-image[j]);
      if(distance<index-1||distance>2*index-3)throw Error('edge collapsed outside the smaller host');
      edgeChecks++;
    }
  }
  return {density_numerator: density.map(String),independence_numerator:independence.map(String),
    difference_numerator:difference.map(String),denominator:5000,verified_F3_edges:F3edges,
    checked_indices:[2,128],surviving_edges_checked:edgeChecks};
}

console.log(JSON.stringify(checkDegreeFreeFormula(physicalAdj()),null,2));
