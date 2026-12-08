function audit(n,p){
  let state=123456789;function random(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state/2**32}
  const M=6*n,r=(p-1)/2,tau=2*Math.PI/p;
  const A=new Int8Array(p),F=new Int8Array(p),B=new Int8Array(p);
  for(let b=0;b<2*n;b++)for(let a=0;a<2*n;a++){
    const x=a+M*b,prob=(1+Math.cos(tau*(M/2*b*b%p)))/2;
    if(random()<prob){A[x]=1;F[x]=1;F[x+r]=-1}
  }
  if(F.reduce((s,x)=>s+x,0)!==0)throw Error('imbalance');
  for(let x=0;x<p;x++)B[x]=random()<(1+F[x])/2?1:0;
  const alpha=B.reduce((s,x)=>s+x,0)/p;
  let maxPhaseError=0,maxCenterCostRatio=0,maxLawError=0;
  let testedFirst=0,heavy=0,negativeFirst=0,siteComparisons=0,distinctTests=0;
  function z(){return [0,0]}
  function acc(z,w,c,s){z[0]+=w*c/p;z[1]+=w*s/p;}
  function coeffCube(field,alpha,offsets,k){
    const ans=z();
    for(let x=0;x<p;x++){let g=1;for(const d of offsets)g*=field[(x+d)%p]-alpha;
      const angle=-tau*(k*x%p);acc(ans,g,Math.cos(angle),Math.sin(angle))}
    return ans;
  }
  for(let k=n/2;k<n;k+=2)for(let a=0;a<n;a++){
    const h=a+M*k,aa=z(),ff=z();
    for(let x=0;x<p;x++){
      const y=(x+h)%p,g=F[x]*F[y],x0=(x-r+p)%p,y0=(y-r+p)%p;
      if(g<0)negativeFirst++;
      if(g!==A[x]*A[y]+A[x0]*A[y0])throw Error('cross term');
      siteComparisons++;
      const ang=-tau*(k*x%p),c=Math.cos(ang),s=Math.sin(ang);acc(aa,A[x]*A[y],c,s);acc(ff,g,c,s);
    }
    const angle=-tau*(k*r%p),c=1+Math.cos(angle),s=Math.sin(angle);
    maxPhaseError=Math.max(maxPhaseError,Math.hypot(ff[0]-aa[0]*c+aa[1]*s,ff[1]-aa[0]*s-aa[1]*c));
    if(Math.hypot(...ff)>=1/11520)heavy++;
    testedFirst++;
    if(a!==0)continue;
    let offsets=[0,h];
    for(let order=1;order<=4;order++){
      if(order>1){let t;do{t=1+Math.floor(random()*(p-1))}while(offsets.some(x=>offsets.includes((x+t)%p)));
        offsets=offsets.concat(offsets.map(x=>(x+t)%p));}
      distinctTests++;
      const real=coeffCube(B,alpha,offsets,k),half=coeffCube(B,.5,offsets,k);
      const err=Math.hypot(real[0]-half[0],real[1]-half[1]);
      const cap=offsets.length*Math.abs(alpha-.5);
      if(err>cap+1e-13)throw Error('recentering');
      if(cap>0)maxCenterCostRatio=Math.max(maxCenterCostRatio,err/cap);
      for(let x=0;x<p;x++){
        let m=1,pred=1;
        for(const d of offsets){const fx=F[(x+d)%p];m*=(1+fx)/2*.5+(1-fx)/2*(-.5);pred*=fx}
        maxLawError=Math.max(maxLawError,Math.abs(m-2**(-offsets.length)*pred));
      }
    }
  }
  if(negativeFirst||maxPhaseError>1e-12||maxLawError!==0)throw Error('identities');
  return {n,p,first_marks:testedFirst,heavy,negative_first_products:negativeFirst,site_comparisons:siteComparisons,balanced_sum:F.reduce((s,x)=>s+x,0),color_size:B.reduce((s,x)=>s+x,0),distinct_cubes:distinctTests,max_center_error_fraction:maxCenterCostRatio,max_rounding_identity_error:maxLawError,max_shift_identity_error:maxPhaseError};
}
console.log(JSON.stringify([[8,2309],[12,5189],[16,9221],[24,20743]].map(x=>audit(...x)),null,2));
