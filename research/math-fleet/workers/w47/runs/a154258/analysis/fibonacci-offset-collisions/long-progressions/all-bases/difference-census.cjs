function fullGaps(T) {
  const lim=BigInt(T),f=[0n,1n];
  while (f.at(-1)<=lim)f.push(f.at(-1)+f.at(-2));
  const K=Math.max(6,f.length-1+3);
  while(f.length<=2*K)f.push(f.at(-1)+f.at(-2));
  const axes=new Set, difference=new Map, values=new Map;
  for(const sq of [false,true])for(let j=sq?2:0;j<=2*K;j++)for(let i=sq?2:0;i<j;i++){
    const gap=sq?f[j]**2n-f[i]**2n:f[j]-f[i];
    if(gap<=0n||gap>lim)continue;
    axes.add(Number(gap));
  }
  for(let s=2;s<=2*K;s++)for(let t=2;t<=K;t++)if((f[s]%2n)||(f[t]%2n)){
    const shift=f[s]+f[t]**2n;if(!values.has(shift))values.set(shift,[s,t]);
  }
  const v=[...values].sort((a,b)=>a[0]<b[0]?-1:1);
  for(let j=1;j<v.length;j++)for(let i=j-1;i>=0;i--){
    const gap=v[j][0]-v[i][0];if(gap>lim)break;
    const g=Number(gap);if(!difference.has(g))difference.set(g,[...v[i][1],...v[j][1]]);
  }
  for(const g of axes)if(!difference.has(g))throw Error("unwitnessed axis "+g);
  return {K,axes,difference,f,v};
}
function leastSteps(kmax,T) {
  const {K,axes,difference,v}=fullGaps(T),record=[];
  let covered=1;
  for(let d=1;covered<kmax;d++){
    if((kmax-1)*d>T)break;
    let h=1;while(h<kmax&&!difference.has(h*d))h++;
    if(h>covered){record.push({length_from:covered+1,length_to:h,step:d});covered=h}
  }
  return {limit:T,rectangle:[2*K,K],eligible_shifts:v.length,axis_gaps:axes.size,full_gaps:difference.size,record};
}
if(require.main===module)console.log(JSON.stringify(leastSteps(1024,15000000),null,2));
module.exports={fullGaps,leastSteps};
