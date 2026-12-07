function check(){
  function assert(b,msg){if(!b)throw Error(msg)}
  function vectors(n){let a=[];for(let i=0;i<3**n;i++){let j=i,v=[];for(let k=0;k<n;k++){v.push(j%3-1);j=Math.floor(j/3)}a.push(v)}return a}
  let all=0,admissible=0,nonzero=0,maximum=0,hist=[0,0,0],pivots=0;
  for(const x of vectors(9)){all++;let good=true;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let k=0;k<3;k++)for(let l=k+1;l<3;l++)if(Math.abs(x[3*i+k]*x[3*j+l]-x[3*i+l]*x[3*j+k])>1)good=false;if(!good)continue;
    admissible++;let [a,b,c,d,e,f,g,h,i]=x,det=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);assert(Math.abs(det)<=2,"three-minor bound");assert(a*det===(a*e-b*d)*(a*i-c*g)-(a*f-c*d)*(a*h-b*g),"pivot identity");if(a)pivots++;maximum=Math.max(maximum,Math.abs(det));hist[Math.abs(det)]++;if(det)nonzero++;
  }
  let pairs=0,parallel=0;
  for(const a of vectors(4))for(const b of vectors(4)){if(!a.some(x=>x)||a.some((x,j)=>(x===0)!==(b[j]===0)))continue;let good=true;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(Math.abs(a[i]*b[j]-a[j]*b[i])>1)good=false;if(!good)continue;pairs++;assert(a.every((x,j)=>x===b[j])||a.every((x,j)=>x===-b[j]),"support sign");parallel++}
  let weakFailures=0,deepFailures=0,minW=Infinity,minD=Infinity;
  for(let w=0;w<=40;w++)for(let d1=0;d1<=w;d1++)for(let d2=0;d2<=w;d2++){if(d1+d2<=w)continue;if(d1+2<=w&&d2+2<=w){weakFailures++;minW=Math.min(minW,w);assert(w>=5,"width");if(d1+3<=w&&d2+3<=w){deepFailures++;minD=Math.min(minD,d1,d2);assert(d1>=4&&d2>=4,"defect")}}}
  const P=[2,3,5,7,11],T=p=>p===2?12:p===3?15:p===5?18:19,thresholds=[];let cuts=0;
  for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){let p=P[i],q=P[j],B=T(p),C=T(q),r=B+C-8;for(let b=0;b<=40;b++)for(let c=0;c<=40;c++)if(b+4>=B&&c+4>=C){cuts++;assert(b+c>=r,"threshold")}thresholds.push([p,q,r])}
  return {three_matrices:all,admissible_three_matrices:admissible,nonsingular_three_matrices:nonzero,absolute_determinant_histogram:hist,maximum_abs_det:maximum,nonzero_top_left_pivots:pivots,admissible_same_support_pairs:pairs,parallel_pairs:parallel,weak_failed_cut_profiles:weakFailures,minimum_failed_cut_width:minW,deep_failed_cut_profiles:deepFailures,minimum_deep_defect:minD,threshold_scalar_checks:cuts,thresholds};
}
console.log(JSON.stringify(check(),null,2));
