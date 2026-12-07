function quadraticResidueTally(dim){
 const results=new Map();const key=z=>z.join(',');
 results.set(key([3**(dim-1),3**(dim-1),3**(dim-1)]),['nonconstant on radical']);
 for(let r=0;r<=dim;r++)for(const neg of [0,1]){if(r===0&&neg)continue;let b=[1,0,0];for(let i=0;i<r;i++){const sign=neg&&i===0?2:1;b=b.map((n,j)=>n+2*b[(j-sign+3)%3])}
   b=b.map(n=>n*3**(dim-r));for(let off=0;off<3;off++){const x=b.map((_,j)=>b[(j-off+3)%3]);
   const k=key(x);let v=results.get(k)||[];v.push([r,neg,off]);results.set(k,v)}
 }
 return results;
}
function chartHistograms(ell,callback) {
 const xs=[18,17,16,10,9,11,15,12],cost=xs.map(n=>(n-8)*(n-13)*(n-14)),counts=new Int32Array(19);let hits=0;
 function search(i,k,A,B,used){
  if(i===xs.length){
   if(k)return;const b=(B-10*A)/3,a=(A-6*b)/5,z=729-used-a-b;
   if(!Number.isInteger(b)||!Number.isInteger(a)||Math.min(a,b,z)<0)return;
   counts[8]=z;counts[13]=a;counts[14]=b;hits++;callback(counts);return;
  }
  const n=xs[i],u=n-8,v=n*(n-1)/2-28;
  if(i===xs.length-1){if(k%cost[i])return;const c=k/cost[i];counts[n]=c;search(i+1,0,A-c*u,B-c*v,used+c);return}
  for(let c=0;c<=Math.floor(k/cost[i]);c++){counts[n]=c;search(i+1,k-c*cost[i],A-c*u,B-c*v,used+c)}
 }
 search(0,1296-162*ell,1944,19764,0);return hits;
}
function compatibleThirdMoment(pattern, layerTotal) {
 const n=Array.from({length:11},(_,i)=>i+8),M=[0,1,2].map(j=>n.map(k=>+(k%3===j)));M.push(n,n.map(k=>k*(k-1)/2));
 const rhs=[...pattern,7776,40176];if(layerTotal!==null){M.push(n.map(k=>k%3===1?k:0));rhs.push(layerTotal)}
 const d=M.length;
 function det(A){if(A.length===1)return A[0][0];let s=0;for(let i=0;i<A.length;i++)if(A[0][i])s+=(i%2?-1:1)*A[0][i]*det(A.slice(1).map(r=>r.filter((_,j)=>j!==i)));return s}
 let min=null,max=null,bases=0;const choose=(js,j)=>{
  if(js.length<d){for(let k=j;k<=11-(d-js.length);k++)choose([...js,k],k+1);return}
  const V=M.map(row=>js.map(i=>row[i])),den=det(V);if(!den)return;
  let num=js.map((_,j)=>det(V.map((v,i)=>v.map((u,h)=>j===h?rhs[i]:u))));
  if(den<0)num=num.map(v=>-v);
  const e=Math.abs(den);if(num.some(v=>v<0))return;
  bases++;const t=num.reduce((s,v,j)=>{const k=n[js[j]];return s+v*k*(k-1)*(k-2)/6},0);
  if(min===null||t*min[1]<min[0]*e)min=[t,e];if(max===null||t*max[1]>max[0]*e)max=[t,e];
 };choose([],0);
 return {pattern,layerTotal,basic_histograms:bases,min,max,possible:!!min&&min[0]<=133920*min[1]&&max[0]>=133731*max[1]};
}
function check(){
 const Q=quadraticResidueTally(6),results=[];
 for(let ell=0;ell<=7;ell++){
  let quadratic=0,remaining=0,forcedDistribution=0;
  const hist=chartHistograms(ell,b=>{
    const N=[0,0,0],T=[0,0,0];for(let n=8;n<=18;n++){N[n%3]+=b[n];T[n%3]+=n*b[n]}
    const key=N.join(',');if(!Q.has(key))return;quadratic++;
    if(key!=='0,243,486')throw Error('unexpected quadratic profile');forcedDistribution++;
    if(![2511,2592,2754].includes(T[1]))return;remaining++;
  });
  if(remaining)throw Error('a chart distribution passed');
  results.push({ell,histograms:hist,quadratic_profiles:quadratic,rank_one_profiles:forcedDistribution,remaining});
 }
 const patterns=[...Q.keys()].map(k=>compatibleThirdMoment(k.split(',').map(Number),null));
 const only=patterns.filter(q=>q.possible);if(only.length!==1||only[0].pattern.join(',')!=='0,243,486')throw Error('different rational feasibility result');
 const layers=[2511,2592,2754].map(v=>compatibleThirdMoment([0,243,486],v));
 if(layers.some(q=>q.possible))throw Error('rank-one layer was feasible');
 return {direct_histograms:results,quadratic_profiles:Q.size,
  rationally_feasible_before_rank_one:only.map(q=>q.pattern),rank_one_lower_bounds:layers.map(q=>({layer_total:q.layerTotal,minimum_third_moment:q.min[0]/q.min[1]})),
  allowed_third_moment_upper_bound:133920,remaining:0};
}
console.log(JSON.stringify(check(),null,2));
