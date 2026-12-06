"use strict";
function replay(){
 const stats={graphs:0,anchor_sets:0,mono_sets:0,eligible_families:0,projection_checks:0,cover_checks:0,aggregate_checks:0,averaged_checks:0,positive_deficits:0,failures:0};
 function ck(x){if(!x)throw Error("assertion failed")}
 function bin(n,k){let a=1;for(let j=1;j<=k;j++)a=a*(n-j+1)/j;return Math.round(a)}
 function inspect(n,a,ts){
  stats.graphs++;let q=Array(n).fill(0),T=0;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)q[i]+=a[i*n+j];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let c=0;for(let z=0;z<n;z++)if(a[i*n+z]===a[i*n+j]&&a[j*n+z]===a[i*n+j])c++;T=Math.max(T,c)}
  const slack=4*T+5-n;ck(slack>=0);
  for(let t of ts){
   const K={2:2,3:6,4:18}[t];if(n<K||t>n-2)continue;
   const d=2**t, M=bin(n,t), C=bin(K,t);
   const good=Array.from({length:n},(_,i)=>i).filter(i=>4*t*Math.abs(q[i])<=n-2);
   const all=Array.from({length:n},(_,i)=>i);
   let B=0,U=0,S=[0,0],local=[];
   function enumerate(P,start){
    if(P.length<t){for(let i=start;i<=n-(t-P.length);i++)enumerate([...P,i],i+1);return}
    stats.anchor_sets++;const color=a[P[0]*n+P[1]];let mono=true;
    for(let i=0;i<t;i++)for(let j=i+1;j<t;j++)if(a[P[i]*n+P[j]]!==color)mono=false;
    const pattern=color===1?d-1:0;let vs=[],cs=[];
    for(let ix=0;ix<2;ix++){
     const G=ix===0?all:good,x=Array(d).fill(0);let m=0;
     for(const w of G){if(P.includes(w))continue;let b=0;for(let i=0;i<t;i++)if(a[w*n+P[i]]===1)b+=2**i;x[b]++;m++}
     const V=d*x.reduce((s,v)=>s+v*v,0)-m*m,c=x[pattern];ck(V>=0);ck((d*c-m)**2<=(d-1)*V);stats.projection_checks++;S[ix]+=V;vs.push(V);cs.push(c);
    }
    if(mono){B++;stats.mono_sets++;U=Math.max(U,cs[0]);local.push({vs,cs})}
   }
   enumerate([],0);ck(B*C>=M);stats.cover_checks++;
   for(let ix=0;ix<2;ix++){
    const g=(ix===0?all:good).length,delta=Math.max(0,g-t-d*U);
    if(delta>0)stats.positive_deficits++;
    for(const row of local){ck(row.cs[ix]<=U);ck(delta**2<=(d-1)*row.vs[ix]);}
    ck(B*delta**2<=(d-1)*S[ix]);ck(M*delta**2<=C*(d-1)*S[ix]);stats.aggregate_checks+=2;stats.eligible_families++;
   }
   if(16*t*t*slack<=n){
    ck(3*(n-good.length)<=64*t*t*slack);
    ck(S[1]<=M*((d-1)*n+30*t*t*slack*n));stats.averaged_checks+=2;
   }
  }
 }
 for(let n=4;n<=6;n++){const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);for(let mask=0;mask<2**pairs.length;mask++){const a=new Int8Array(n*n);pairs.forEach(([i,j],k)=>a[i*n+j]=a[j*n+i]=(mask&(1<<k))?1:-1);inspect(n,a,[2,3])}}
 for(const p of [5,13,17,29,37,41]){const sq=new Set();for(let x=1;x<p;x++)sq.add(x*x%p);for(let del=0;del<=2;del++){let n=p-del;if(n<4)continue;const a=new Int8Array(n*n);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)a[i*n+j]=a[j*n+i]=sq.has((j-i)%p)?1:-1;inspect(n,a,[2,3,4])}}
 return stats;
}
console.log(JSON.stringify(replay(),null,2));
