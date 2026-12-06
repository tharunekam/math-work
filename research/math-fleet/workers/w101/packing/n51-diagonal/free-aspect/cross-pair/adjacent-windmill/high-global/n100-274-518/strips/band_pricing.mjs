/** A straight cut yields two vertical column stacks at each x-coordinate.
 * Assign an integer weight to each tile label. The sum of its cell weights is
 * fixed by its area. If 518 times the two least-cost distinct-label stacks
 * exceeds that fixed value, a tiling with the specified cut is impossible.
 * A numerical search proposes prices; only the final exact integer test
 * certifies an exclusion. A missing subset-sum excludes a cut directly. */
export function bandPricing(labels,width,height,iterations=240) {
 const area=labels.map(k=>k*(k+1)), total=area.reduce((a,b)=>a+b,0), dims=[height,width-height],n=labels.length;
 if(total!==width*width)throw Error('Inventory area mismatch');
 function least(weight){
   const cost=new Float64Array(width+1).fill(Infinity);cost[0]=0;const chosen=Array.from({length:n},()=>new Int8Array(width+1));
   for(let j=0;j<n;j++){let k=labels[j],w=weight[j];for(let t=width;t>=k;t--){let a=cost[t-k]+k*w,b=t>k?cost[t-k-1]+(k+1)*w:Infinity;
    if(a<cost[t]||b<cost[t]){if(a<=b){cost[t]=a;chosen[j][t]=1}else{cost[t]=b;chosen[j][t]=2}}}}
   const g=area.map(a=>-a);
   let impossible=false;for(let t of dims){if(!Number.isFinite(cost[t])){impossible=true;continue;}for(let j=n-1;j>=0;--j){let take=chosen[j][t];if(take){let h=labels[j]+take-1;g[j]+=width*h;t-=h;}}if(t)throw Error('tracing');}
   return {cost:dims.map(h=>Number.isFinite(cost[h])?cost[h]:null),g,impossible};
 }
 let d=area.map((a,i)=>((i*19+height*3)%17)-8);
 for(let it=0;it<iterations;it++){const opt=least(d);
  if(opt.impossible)return {height,status:'no boundary sum',cost:opt.cost,iterations:it+1};
  let val=opt.g.reduce((t,g,i)=>t+g*d[i],0),norm=d.reduce((s,x)=>s+x*x,0),max=Math.max(...d.map(Math.abs));
  if(val>1e-7&&max>0){const weight=d.map(y=>Math.round(y*100000/max));const exact=least(weight);
   const lower=width*(exact.cost[0]+exact.cost[1]),available=weight.reduce((s,w,i)=>s+w*area[i],0);
   if(lower>available)return {height,status:'excluded',iterations:it+1,prices:weight,cost:exact.cost,available,lower,margin:lower-available};}
  const length=opt.g.reduce((s,g,i)=>s+(g-d[i])**2,0);if(length===0)break;
  const x=Math.min(1,Math.max(0,(norm-val)/length));d=d.map((p,i)=>p+x*(opt.g[i]-p));
 }
 return {height,status:'open',iterations};
}
