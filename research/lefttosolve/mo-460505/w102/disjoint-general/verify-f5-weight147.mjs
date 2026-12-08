// Exact integer certificate replay; no optimizer required.
function verify(){
 const t=91,w=147,K=2*t-w+1;const certs=[
 [[36,36,36,39],[0,0,0,0,0,0,1,2,-1,-2],-222,11],
 [[36,36,37,38],[0,0,0,0,0,0,1,2,-1,-2],-112,11],
 [[36,36,38,37],[2,0,-1,0,0,0,0,0,0,0],-108,11],
 [[36,37,37,37],[2,-1,-1,0,2,0,-1,2,-1,2],-146,9],
 [[36,37,38,36],[2,1,-1,0,-2,0,-1,-2,1,2],-218,11]];
 const assert=(x)=>{if(!x)throw Error("certificate failure")};
 const pairs=[];for(let a=1;a<5;a++)for(let b=a;b<5;b++)pairs.push([a,b]);
 const key=(a)=>a.join(",");
 const canon=(N)=>[1,2,3,4].map(a=>key([1,2,3,4].map(i=>N[a*i%5-1]))).sort()[0];
 const seen=new Set(),certKeys=new Set(certs.map(c=>key(c[0])));let ordered=0;
 for(let a=K;a<=w-3*K;a++)for(let b=K;b<=w-a-2*K;b++)for(let c=K;c<=w-a-b-K;c++){
  const N=[a,b,c,w-a-b-c];ordered++;const z=canon(N);assert(certKeys.has(z));seen.add(z);
 }
 assert(ordered===20&&seen.size===5);
 const lines=[...pairs];for(let a=1;a<5;a++)for(let b=a;b<5;b++)for(let c=b;c<5;c++)lines.push([a,b,c]);
 assert(lines.length===30);
 const rows=[];
 for(const [N,y,expected,count] of certs){
  const b=pairs.map(([a,c])=>a===c?N[a-1]*(N[a-1]-1)/2:N[a-1]*N[c-1]);
  const dot=y.reduce((s,x,i)=>s+x*b[i],0);assert(dot===expected&&dot<0);
  let allowed=0;
  for(const L of lines){
   const c=(5-L.reduce((s,x)=>s+x,0)%5)%5;
   if(c&&N[c-1]<K+L.length-1+L.filter(a=>a===c).length)continue;
   let z=0;
   for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++)z+=y[pairs.findIndex(p=>p[0]===L[i]&&p[1]===L[j])];
   assert(z>=0);allowed++;
  }
  assert(allowed===count);rows.push({N,allowed,dot});
 }
 return {t,w,K,ordered,orbits:seen.size,rows};
}
console.log(JSON.stringify(verify()));
