'use strict';
function audit(scales){
 const n=48,N=48n,Q=10n**9n,a=scales(n),w=a.map((x,i)=>a.map(y=>(x*y)**2n));
 const samples=[];let state=41791;
 function rand(k){state=(Math.imul(1664525,state)+1013904223)>>>0;return state%k;}
 function add(tag,p){const delta=p.map((v,i)=>BigInt(v-i)),L=delta.reduce((s,v)=>s+v*v,0n);if(!L)return;
  let c=0n,eu=0n,even=0n,odd=0n;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){const x=delta[Math.abs(i-j)],y=delta[Math.abs(n-1-i-j)],m=w[i][j];c+=m*x*y;eu+=m*x*x;even+=m*(x+y)**2n;odd+=m*(x-y)**2n;}
  if(even!==2n*(eu+c)||odd!==2n*(eu-c))throw Error('signed-sector trace identity');
  const bound=186n*N*N*Q**4n*L;
  if(1000n*c>bound||1000n*(-c)>464n*N*N*Q**4n*L)throw Error('sample trace');
  samples.push([tag,Number(L),Number(1000000n*c/(N*N*Q**4n*L)),Number(1000000n*eu/(N*N*Q**4n*L))]);
 }
 const id=Array.from({length:n},(_,i)=>i);
 for(const [tag,start] of [['odd-adjacent',1],['even-adjacent',2]]){const p=id.slice();for(let i=start;i+1<n;i+=2)[p[i],p[i+1]]=[p[i+1],p[i]];add(tag,p);}
 {const f=id.slice();for(const [i,j]of [[16,19],[21,28]])[f[i],f[j]]=[f[j],f[i]];add('positive-two-transpositions',f);}
 for(let t=0;t<100;t++){const f=id.slice();for(let j=0;j<1+t%8;j++){const u=1+rand(44),v=u+1+rand(3);[f[u],f[v]]=[f[v],f[u]];}add('sample-'+t,f);}
 return {n,samples:samples.length,fixtures:samples.slice(0,3),minSigned:Math.min(...samples.map(x=>x[2])),maxSigned:Math.max(...samples.map(x=>x[2]))};
}
module.exports={audit};
