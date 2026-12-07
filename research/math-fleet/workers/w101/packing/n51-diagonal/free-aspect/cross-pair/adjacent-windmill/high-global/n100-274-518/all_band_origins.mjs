/** Reuse each integral four-band price certificate over every viable
 * origin of the same fixed donor. Width minima are independently rebuilt
 * for all widths by 0/1 knapsack; traces used by price search are untrusted. */
function allBandOrigins(side,donor,labels,wideBandPatterns,wideSampledBands,fractionalBands,
                        {iterations=120,jointLimit=15000,oneLimit=10000}={}) {
  const [w,h]=donor,W=side-w,H=side-h,max=Math.max(W,H),D=Math.max(...labels.map(k=>k+1));
  const cx=Math.ceil(h/D),cy=Math.ceil(w/D),patterns=wideBandPatterns(labels,max),dual=fractionalBands(labels,patterns);
  const singles={};for(const [m,z]of [[cx,W],[cy,H]]){
    if(!singles[m])singles[m]=[];for(let i=singles[m].length;i<=z;i++){
      const r=wideSampledBands(patterns,[i],[m],oneLimit);singles[m].push([r.status,r.nodes]);}}
  const X=[],Y=[];
  for(let i=0;2*i<=W;i++)if(singles[cx][i][0]!=='excluded'&&singles[cx][W-i][0]!=='excluded')X.push(i);
  for(let i=0;2*i<=H;i++)if(singles[cy][i][0]!=='excluded'&&singles[cy][H-i][0]!=='excluded')Y.push(i);
  const points=X.flatMap(x=>Y.map(y=>[x,y])),removed=new Int32Array(points.length);removed.fill(-1);
  const certs=[],joint=[];
  function pricesAtAllWidths(prices){
    const dp=new Float64Array(max+1);dp.fill(Infinity);dp[0]=0;
    for(let i=0;i<labels.length;i++){const k=labels[i];
      for(let j=max;j>=k;j--)dp[j]=Math.min(dp[j],dp[j-k]+prices[i],j>k?dp[j-k-1]+prices[i]:Infinity);}
    return dp;
  }
  // Process central candidates first, where a price often proves many origins.
  const order=points.map((_,i)=>i).sort((a,b)=>points[b][0]+points[b][1]-points[a][0]-points[a][1]);
  for(const idx of order){
    if(removed[idx]>=0)continue;const [x,y]=points[idx],widths=[x,W-x,y,H-y];
    const r=dual.search(widths,[h,h,w,w],iterations);if(r.status!=='excluded')continue;
    const dp=pricesAtAllWidths(r.prices),supply=r.prices.reduce((s,p,i)=>s+p*(labels[i]+1),0);
    const xs=X.map(a=>(dp[a]+dp[W-a])*h),ys=Y.map(b=>(dp[b]+dp[H-b])*w);
    let count=0,minMargin=Infinity;
    for(let j=0;j<points.length;j++)if(removed[j]<0){
      const margin=xs[Math.floor(j/Y.length)]+ys[j%Y.length]-supply;
      if(margin>0){removed[j]=certs.length;count++;minMargin=Math.min(minMargin,margin);}}
    if(removed[idx]<0)throw Error('Proposed prices failed independent knapsack verification');
    certs.push({origin:[x,y],prices:r.prices,supply,count,minMargin});
  }
  for(let j=0;j<points.length;j++)if(removed[j]<0){const [x,y]=points[j];
    const d=wideSampledBands(patterns,[x,W-x,y,H-y],[cx,cx,cy,cy],jointLimit);
    joint.push([x,y,d.status,d.nodes]);}
  return {side,donor,labels,spacing:D,singles,X,Y,certs,joint,
    upToSymmetry:(Math.floor(W/2)+1)*(Math.floor(H/2)+1),
    afterSingle:points.length,afterPrices:joint.length,remaining:joint.filter(row=>row[2]!=='excluded').map(row=>row.slice(0,2))};
}
export {allBandOrigins};