'use strict';
// Arithmetic replay for the finite rank-map countermodel. No B3 hypothesis is asserted.
function run(m) {
  if(!Number.isSafeInteger(m)||m<1||m>3)throw Error('m must be in 1..3 for this all-pairs Number replay');
  const n=13**m,g=Array(n).fill(0),a=Array(n).fill(0);
  for(let i=1;i<n;i++){g[i]=2197*g[Math.floor(i/13)]+i%13;a[i]=(61*g[i]+i)/2;if(!Number.isSafeInteger(a[i]))throw Error('non-integer');}
  let edges=0,checks=0,spreadSlack=Infinity,maxDigitGap=0;
  for(let x=0;x<n;x++)for(let y=x+1;y<n;y++){
    let dist=y-x,gap=a[y]-a[x],slack=6*gap-dist**3;checks++;spreadSlack=Math.min(spreadSlack,slack);
    if(slack<=0)throw Error('signed-diameter failure');
    if(gap<=dist**3)continue;edges++;
    let H=1;while(Math.floor(x/(13*H))!==Math.floor(y/(13*H)))H*=13;
    let delta=Math.floor(y/H)%13-Math.floor(x/H)%13;
    maxDigitGap=Math.max(maxDigitGap,delta);if(delta>=7)throw Error('separated leading digits formed an edge');
  }
  return {depth:m,vertices:n,pairs:checks,strictCubicEdges:edges,minimumSpreadSlack:spreadSlack,largestFirstDifferentDigitGapAmongEdges:maxDigitGap,cliqueUpper:7**m};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify([1,2,3].map(run),null,2));
