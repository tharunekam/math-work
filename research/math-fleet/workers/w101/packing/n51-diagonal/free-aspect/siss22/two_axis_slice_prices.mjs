// Consider all row and column slices of a square together. An oblong with
// label k occurs on k+1 slices with cross-section k and k slices with
// cross-section k+1, regardless of orientation. Every slice has exact total
// width S and uses a label at most once. Arbitrary integer prices on the
// two possible widths therefore give a checkable packing inequality.
export function priceSlice(side,labels,prices) {
  const n=labels.length, values=new Float64Array(side+1);
  values.fill(-Infinity);values[0]=0;
  const choices=Array.from({length:n},()=>new Int8Array(side+1));
  for(let i=0;i<n;i++){
    const k=labels[i],choice=choices[i];
    for(let w=side;w>=k;w--){let best=values[w],code=0;
      const a=values[w-k]+prices[2*i];if(a>best){best=a;code=1;}
      if(w>k){const b=values[w-k-1]+prices[2*i+1];if(b>best){best=b;code=2;}}
      values[w]=best;choice[w]=code;
    }
  }
  const selected=new Float64Array(n*2);let w=side;
  if(Number.isFinite(values[side]))for(let i=n-1;i>=0;i--){
    const c=choices[i][w];if(c){selected[2*i+c-1]=1;w-=labels[i]+c-1;}
  }
  return {maximum:values[side],selected};
}
export function findSliceInequality(side,labels,iterations=2500) {
  const n=labels.length,req=labels.flatMap(k=>[k+1,k]),goal=Float64Array.from(req,z=>z/(2*side));
  let p=priceSlice(side,labels,new Float64Array(2*n));
  if(!Number.isFinite(p.maximum))return {status:"no legal slice"};
  const estimate=p.selected.slice(),gradient=new Float64Array(2*n);let gap=Infinity;
  for(let i=0;i<iterations;i++){
    for(let j=0;j<2*n;j++)gradient[j]=goal[j]-estimate[j];
    p=priceSlice(side,labels,gradient);
    let support=0,stepDot=0,length=0;
    for(let j=0;j<2*n;j++){support+=goal[j]*gradient[j];const d=p.selected[j]-estimate[j];stepDot+=gradient[j]*d;length+=d*d;}
    if(support>p.maximum+1e-8) {
      const prices=Array.from(gradient,v=>Math.round(v*10000000)),w=priceSlice(side,labels,prices).maximum;
      const required=prices.reduce((s,v,j)=>s+v*req[j],0),cap=2*side*w;
      if(required>cap)return {status:"excluded",iterations:i+1,prices,oneSliceMaximum:w,required,capacity:cap};
    }
    const step=length?Math.max(0,Math.min(1,stepDot/length)):0;
    for(let j=0;j<2*n;j++)estimate[j]+=step*(p.selected[j]-estimate[j]);
    gap=goal.reduce((s,v,j)=>s+(v-estimate[j])**2,0);
    if(gap<1e-13||!step)break;
  }
  return {status:"no separating inequality found",squaredApproximationError:gap};
}
