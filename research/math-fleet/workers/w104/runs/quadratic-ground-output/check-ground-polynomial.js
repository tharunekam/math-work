"use strict";
function checkGroundPolynomial(m,poly) {
  const q=2**m,N=q*q,mask=N-1,exp=new Int32Array(2*mask),log=new Int32Array(N);log.fill(-1);
  let v=1;
  for(let j=0;j<mask;j++){
    if(log[v]>=0)throw Error("short field period");
    exp[j]=exp[j+mask]=v;log[v]=j;v<<=1;if(v&N)v^=poly;
  }
  if(v!==1)throw Error("period does not close");
  const power=(x,d)=>x?exp[d*log[x]%mask]:(d===0?1:0);
  const mul=(x,y)=>x&&y?exp[log[x]+log[y]]:0;
  const div=(x,y)=>{if(!y)throw Error("zero denominator");return x?exp[log[x]+mask-log[y]]:0};
  const K=[],S=[];
  for(let u=0;u<N;u++)if(power(u,q)===u){
    K.push(u);let tr=0,z=u;for(let j=0;j<m;j++){tr^=z;z=mul(z,z);}
    if(tr===1)S.push(u);else if(tr!==0)throw Error("absolute trace");
  }
  const previous=new Int32Array(N),current=new Int32Array(N);for(const u of K)current[u]=1;
  let edges=0,repeat=0,outputs=0;
  for(let d=1;d<=mask;d++){
    const physical=new Int32Array(N),predicted=new Int32Array(N);
    for(let x=0;x<N;x+=2)physical[power(x,d)^power(x+1,d)]++;
    for(const u of K)predicted[current[u]]++;
    for(let j=0;j<S.length;j++)for(let i=0;i<j;i++){
      const t=S[j],s=S[i],w=current[t];if(w!==current[s])continue;
      edges++;
      const r=t^s,B=mul(t,previous[t])^mul(s,previous[s]),den=power(r,d);
      const A=div(mul(B,current[r])^mul(mul(w,r),previous[r]),den);
      const C=div(mul(B,B)^mul(B,w)^mul(mul(w,w),r),den);
      let n=0;
      for(const y of K)if((mul(y,y)^mul(A,y)^C)===0){predicted[y]+=A?2:4;n++;}
      if(n!==(A?2:1))throw Error("quadratic does not split");if(!A)repeat++;
    }
    for(const y of K){outputs++;if(physical[y]!==predicted[y])throw Error(JSON.stringify([m,d,y,physical[y],predicted[y]]));}
    for(const u of K){let tmp=current[u]^mul(u,previous[u]);previous[u]=current[u];current[u]=tmp;}
  }
  return {half_degree:m,polynomial:poly,exponents:mask,compared_ground_output_histograms:mask,individual_output_multiplicities:outputs,edges,repeated_quadratics:repeat};
}
console.log(JSON.stringify([[2,19],[3,67],[4,285],[5,1033]].map(a=>checkGroundPolynomial(...a)),null,2));
