function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function addRational(a,b){const n=a[0]*b[1]+b[0]*a[1],d=a[1]*b[1],g=gcd(n,d);return[n/g,d/g]}
function frequencies(h){
  const fib=[];let x=0,y=1%h;
  do{fib.push(x);[x,y]=[y,(x+y)%h]}while(x!==0||y!==1%h);
  const P=Number(BigInt(fib.length)*3n/gcd(BigInt(fib.length),3n)),counts=Array(h).fill(0);
  for(let i=0;i<P;i++)for(let j=0;j<P;j++)if(i%3||j%3)counts[(fib[i%fib.length]+fib[j%fib.length]**2)%h]++;
  if(9*counts.reduce((a,b)=>a+b,0)!==8*P**2)throw Error("joint eligibility");
  let n=counts.reduce((x,y)=>x+BigInt(y)**2n,0n),d=8n*BigInt(P)**4n,g=gcd(n,d);
  return {h,P,period:fib.length,counts,part:[n/g,d/g]};
}
function constants(max){
  const out=[];let sum=[0n,1n];for(let h=1;h<max;h++){const f=frequencies(h);sum=addRational(sum,f.part);
    out.push({length:h+1,modulus:h,fibonacci_period:f.period,joint_period:f.P,eligible_residues:f.counts,term:f.part.map(String),constant:sum.map(String),decimal:Number(sum[0])/Number(sum[1])})}return out;
}
function allDifferences(T){
  if(!Number.isSafeInteger(T))throw Error("unsafe bound");
  const bound=BigInt(T),f=[0n,1n];while(f.at(-1)<=bound)f.push(f.at(-1)+f.at(-2));
  const K=Math.max(6,f.length+2);while(f.length<=2*K)f.push(f.at(-1)+f.at(-2));
  const set=new Set;for(let s=2;s<=2*K;s++)for(let t=2;t<=K;t++)if(s%3||t%3)set.add(f[s]+f[t]**2n);
  const values=[...set].sort((a,b)=>a<b?-1:1),gaps=new Set;
  for(let i=0;i<values.length;i++)for(let j=i+1;j<values.length;j++){
    const g=values[j]-values[i];if(g>bound)break;gaps.add(Number(g));}
  for(const square of [false,true]){const lo=square?2:0;for(let i=lo;i<f.length;i++)for(let j=i+1;j<f.length;j++){
    const g=square?f[j]**2n-f[i]**2n:f[j]-f[i];if(g>bound)break;
    if(g>0n&&!gaps.has(Number(g)))throw Error("geometric gap outside rectangle");}}
  return {K,gaps};
}
function census(Ys,lengths) {
  const top=Math.max(...Ys)*(Math.max(...lengths)-1),{K,gaps}=allDifferences(top),u=[];
  for(let Y of Ys){const eligible=new Set,results=[];for(let h=1;h<Math.max(...lengths);h++){
    for(const g of gaps)if(g<=h*Y&&g%h===0)eligible.add(g/h);
    if(lengths.includes(h+1))results.push({length:h+1,bad:eligible.size});
  }u.push({Y,results})}
  return {limit:top,rectangle:[2*K,K],union_gap_count:gaps.size,census:u};
}

if(require.main===module)console.log(JSON.stringify({constants:constants(32),finite:census([10000,1000000,100000000,10000000000],[2,3,4,8,12])},null,2));
