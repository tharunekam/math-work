/** Necessary fractional row/column sums for arbitrary fixed placements.
 * A price is attached to each (unplaced panel, orientation, sweep axis).
 * Every free interval on each line must pay at least its cheapest exact
 * width cover. A rectangle's total payment is at most the larger of its
 * two oriented payments. Prices may be negative because every remaining
 * tile occurs exactly once. Rejections always use integral prices. */
function linePriceGate(side,source,placed) {
 const xs=source.map(([id,w,h])=>[w,h]),n=xs.length,L=side+1;
 const counts=[new Int32Array(L),new Int32Array(L)];
 for(let axis=0;axis<2;axis++){
  const x=axis?2:1,y=axis?1:2,w=axis?4:3,h=axis?3:4,levels=new Set([0,side]);
  for(const p of placed){levels.add(p[y]);levels.add(p[y]+p[h]);}
  const ys=[...levels].sort((a,b)=>a-b),order=placed.slice().sort((a,b)=>a[x]-b[x]);
  for(let j=1;j<ys.length;j++){const low=ys[j-1],dy=ys[j]-low;let end=0;
   for(const p of order)if(p[y]<=low&&low<p[y]+p[h]){if(p[x]>end)counts[axis][p[x]-end]+=dy;end=p[x]+p[w];}
   if(end<side)counts[axis][side-end]+=dy;
  }
 }
 const prev=new Float64Array(L),next=new Float64Array(L),decisions=new Uint8Array(n*L);
 const trace=new Float64Array(L),back=new Float64Array(L);
 function evaluate(prices,wantGradient=false){
  const grad=wantGradient?new Float64Array(4*n):null,minimum=[0,0];let supply=0;
  for(let axis=0;axis<2;axis++){
   prev.fill(Infinity);prev[0]=0;
   for(let i=0;i<n;i++){
    const widths=axis?[xs[i][1],xs[i][0]]:xs[i],a=widths[0],b=widths[1],u=prices[4*i+axis],v=prices[4*i+2+axis];
    for(let j=0;j<L;j++){let best=prev[j],flag=0;
     if(j>=a&&prev[j-a]+u<best){best=prev[j-a]+u;flag=1;}
     if(j>=b&&prev[j-b]+v<best){best=prev[j-b]+v;flag=2;}
     next[j]=best;if(wantGradient)decisions[i*L+j]=flag;
    }prev.set(next);
   }
   for(let j=1;j<L;j++)if(counts[axis][j]){
    if(!Number.isFinite(prev[j]))return {missing:[axis,j]};
    minimum[axis]+=counts[axis][j]*prev[j];
   }
   if(wantGradient){trace.set(counts[axis]);
    for(let i=n-1;i>=0;i--){back.fill(0);
     for(let j=0;j<L;j++)if(trace[j]){const flag=decisions[i*L+j];
      if(!flag)back[j]+=trace[j];
      else{const ori=flag-1,dim=xs[i][axis^ori];grad[4*i+2*ori+axis]+=trace[j];back[j-dim]+=trace[j];}}
     trace.set(back);
    }
   }
  }
  for(let i=0;i<n;i++){
   const [w,h]=xs[i],t=4*i,a=prices[t]*h+prices[t+1]*w,b=prices[t+2]*w+prices[t+3]*h;
   supply+=Math.max(a,b);
   if(grad){const weight=a===b?0.5:(a>b?1:0);grad[t]-=weight*h;grad[t+1]-=weight*w;
    grad[t+2]-=(1-weight)*w;grad[t+3]-=(1-weight)*h;}
  }
  return {minimum,supply,margin:minimum[0]+minimum[1]-supply,grad};
 }
 function verify(prices){
  if(prices.length!==n*4||prices.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>1000000))
    throw Error('Integer prices outside the stored certificate range');
  const {grad,...r}=evaluate(prices);return r;
 }
 function search(iterations=100){
  const power=new Float64Array(4*n),squares=new Float64Array(4*n),scale=[];
  for(const [w,h]of xs)scale.push(h,w,w,h);let best=-Infinity;
  for(let t=0;t<=iterations;t++){
   const price=Array.from(power,(a,i)=>a/scale[i]),r=evaluate(price,true);
   if(r.missing)return {status:'width-excluded',missing:r.missing};
   best=Math.max(best,r.margin);
   if(r.margin>1e-7){
    const factor=1000000/Math.max(...price.map(Math.abs)),exact=price.map(a=>Math.round(a*factor));
    const v=verify(exact);if(v.margin>0)return {status:'excluded',iteration:t,prices:exact,...v};
   }
   for(let i=0;i<power.length;i++){
    const g=r.grad[i]/scale[i];squares[i]+=g*g;power[i]+=g/(Math.sqrt(squares[i])+0.00001);
   }
  }
  return {status:'unresolved',iterations,bestMargin:best};
 }
 return {verify,search,counts:counts.map(v=>Array.from(v).map((x,i)=>[i,x]).filter(q=>q[1]))};
}
export {linePriceGate};