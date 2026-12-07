// Exact polynomial replay and a finite-field witness for the first four powers.
const {fieldChart}=require('./verify_bose_four_difference_fibres');
function normalize(a){a=[...a];while(a.length&&a.at(-1)===0n)a.pop();return a}
function add(a,b,sg=1n){return normalize(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+sg*(b[i]||0n)))}
function polys(n){let z=[[1n],[],[]],sum=[[],[],[]];for(let i=0;i<n;i++){sum=sum.map((p,j)=>add(p,z[j]));z=[normalize([0n,...z[2].map(x=>-x)]),add(z[0],z[2],-1n),add(z[1],z[2],-1n)]}return sum}

function nonunitExample() {
  const p=3,r=6,q=9,order=p**r-1,R=q*q+q+1;
  const {f}=fieldChart(p,r);let a=Array(r).fill(0);a[0]=1;
  const encode=a=>a.reduceRight((s,digit)=>3*s+digit,0);
  const exp=[],log=Array(order+1).fill(-1),red=x=>(x%3+3)%3;
  for(let i=0;i<order;i++){
    let v=encode(a);exp.push(v);log[v]=i;
    const top=a.at(-1);a=f.map((c,j)=>red((j?a[j-1]:0)-c*top));
  }
  const subone=x=>x%3?x-1:x+2;
  for(let u=1;u<order;u++){
    let sites=[0,1,4,13].map(e=>exp[e*u%order]);if(new Set(sites).size!==4)continue;
    const logs=sites.slice(1).map(x=>log[subone(x)]);
    if(logs.every(e=>(e-logs[0])%R===0)){
      const dir=logs[0],theta=exp[(order-dir)%order];
      function plus(x,y){let sum=0,factor=1;for(let j=0;j<r;j++){
        sum+=((x%p+y%p)%p)*factor;x=Math.floor(x/p);y=Math.floor(y/p);factor*=p;
      }return sum;}
      const subfield=[0,...Array.from({length:q-1},(_,j)=>exp[j*R])];
      for(let scale=0;scale<q-1;scale++){
      const shift=scale*R;
      const chartLogs=subfield.map(k=>(log[plus(theta,k)]+shift)%order).sort((a,b)=>a-b);
      const primitive=chartLogs.find(a=>gcd(a,order)===1);
      if(primitive===undefined)continue;
      if(![0,1,4,13].every(n=>chartLogs.includes((n*u-dir+shift+order)%order)))throw Error('chart membership');
      return {scalarRescalingLog:shift,primitiveChartLog:primitive,chartLogs,p,q,fieldPolynomial:[...f,1],primitiveRootPower:u,
      multiplicativeOrder:order/gcd(u,order),lowToHighTernaryEncodings:sites,lineDirectionLogs:logs,scalarLogStep:R};}}
  }throw Error('no example');
}
function gcd(a,b){return b?gcd(b,a%b):a}
function check(ok, description){if(!ok)throw Error(description)}
function mod3Poly(p){return normalize(p.map(x=>(x%3n+3n)%3n))}
function same(a,b){return a.length===b.length && a.every((x,i)=>x===b[i])}
const fourth=polys(4), thirteenth=polys(13), thirtySecond=polys(32);
check(!fourth[1].length&&!fourth[2].length,'fourth power reduction');
check(same(thirteenth[1],[0n,3n,-3n]),'R13 linear coefficient');
check(same(mod3Poly(thirtySecond[2]),[0n,0n,0n,0n,0n,2n,0n,0n,1n]),'R32 quadratic coefficient');
const greedy=[0];
function tripleSums(sites){
  const sums=new Set();
  for(let i=0;i<sites.length;i++) for(let j=i;j<sites.length;j++)
    for(let k=j;k<sites.length;k++) sums.add(sites[i]+sites[j]+sites[k]);
  return sums;
}
for(let x=1;greedy.length<5;x++){
  const s=[...greedy,x],n=s.length;
  if(tripleSums(s).size===n*(n+1)*(n+2)/6)greedy.push(x);
}
check(same(greedy,[0,1,4,13,32]),'greedy reproduction');
const witness=nonunitExample();
check(witness.multiplicativeOrder>13,'four distinct powers');
console.log(JSON.stringify({greedy,distinctTripleSums:tripleSums(greedy).size,
  R13_linear:thirteenth[1].map(String),R32_quadratic_mod3:mod3Poly(thirtySecond[2]).map(String),
  fourSiteExample:witness},null,2));