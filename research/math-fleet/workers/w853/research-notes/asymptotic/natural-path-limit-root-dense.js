"use strict";
function matrixLogDet(a) {
 let s=0;
 for(let i=0;i<a.length;i++){
  const p=a[i][i];
  if(!(p>0))throw Error("positive definite pivot");
  s+=Math.log(p);
  for(let j=i+1;j<a.length;j++){
   const ratio=a[j][i]/p;
   for(let k=i+1;k<a.length;k++)a[j][k]-=ratio*a[i][k];
  }
 }
 return s;
}
function evaluate(n,row){
 const idx=Array.from({length:n},(_,i)=>i),u=idx.map(()=>1/n);
 let err=1,iterations=0,sum=[];
 while(err>6e-15&&iterations<3000){
  sum=idx.map(i=>idx.reduce((s,j)=>s+Math.abs(i-j)*u[j],0));
  err=Math.max(...idx.map(i=>Math.abs(u[i]*sum[i]-1)));
  if(err>6e-15){for(let i=0;i<n;i++)u[i]=Math.sqrt(u[i]/sum[i]);}
  iterations++;
 }
 if(err>6e-15)throw Error("scaling did not converge");
 const mat=sign=>idx.map(i=>idx.map(j=>Number(i===j)+sign*(1/n-u[i]*Math.abs(i-j)*u[j])));
 const F=Math.exp(-(matrixLogDet(mat(1))+matrixLogDet(mat(-1)))/2);
 const lim=1.191226986177;
 const rec={n,iterations,max_row_error:err,determinant_factor:F,n_squared_delta:n*n*(F-lim)};
 if(row){
  const lognFactorial=idx.reduce((s,j)=>s+Math.log(j+1),0);
  const str=row.permanent,logp=Math.log(Number(str.slice(0,15)))+(str.length-15)*Math.log(10);
  const H=Math.exp(logp+2*u.reduce((s,v)=>s+Math.log(v),0)-lognFactorial+n*Math.log(n));
  const low=Number(row.normalizedLower)/1e12,upper=Number(row.normalizedUpper)/1e12;
  if(H<low-5e-10||H>upper+5e-10)throw Error("independent finite normalized reference");
  rec.finite_normalized=H;rec.n_times_relative_correction=n*(H/F-1);
 }
 return rec;
}
function run(rows){return [21,32,40,64,80,120,128,169,256].map(n=>evaluate(n,rows.find(q=>q.order===n)));}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(require(process.argv[2]).rows),null,2));
