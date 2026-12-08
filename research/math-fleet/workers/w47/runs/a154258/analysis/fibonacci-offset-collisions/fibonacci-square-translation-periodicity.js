function eligibleFibersAtRoot(t,cs){
 const f=[0n,1n];while(f.length<=2*t+55)f.push(f.at(-1)+f.at(-2));
 const X=f[t]**2n,largestD=X+BigInt(Math.max(...cs)),h=27444067n*largestD;
 const values=new Map();for(let j=2;f[j]**2n<=h;j++)for(let i=2;f[i]<=h;i++)if((f[i]|f[j])&1n){
   const x=f[i]+f[j]**2n;values.set(x,(values.get(x)||0)+1);}
 const axes=new Set();for(let i=3;f[i]-f[i-1]<=largestD;i++)for(let s=2;s<i;s++)axes.add(f[i]-f[s]);
 for(let j=3;f[j]**2n-f[j-1]**2n<=largestD;j++)for(let k=2;k<j;k++)axes.add(f[j]**2n-f[k]**2n);
 return cs.map(c=>{const d=X+BigInt(c);if(d<=0n)return null;if(axes.has(d))return "axis";let distinct=0,labelled=0;
 for(const [x,m] of values){const n=values.get(x+d);if(n){distinct++;labelled+=m*n}}return [distinct,labelled]});
}
function replayFar(t,shifts){
 let f=[0n,1n];const ds=shifts.map(c=>BigInt(c));while(f.length<=t)f.push(f.at(-1)+f.at(-2));
 const center=f[t]*f[t],bound=27444067n*(center+32n);while(f.at(-1)<=bound)f.push(f.at(-1)+f.at(-2));
 let label=[];for(let i=2;f[i]<=bound;i++){for(let j=2;f[j]*f[j]<=bound;j++){if(f[i]%2n===0n&&f[j]%2n===0n)continue;label.push(f[i]+f[j]*f[j])}}
 label.sort((a,b)=>a<b?-1:a>b?1:0);let vs=[],multiplicity=[];for(const a of label){if(a!==vs.at(-1)){vs.push(a);multiplicity.push(1)}else multiplicity[multiplicity.length-1]++}
 return ds.map(c=>{if([-1n,-4n,-9n,-25n].includes(c))return "axis";let sub=0,sup=0,distinct=0,labeled=0;const delta=center+c;
 while(sup<vs.length){let gap=vs[sup]-vs[sub];if(gap<delta){sup++;continue}if(gap>delta){sub++;continue}distinct++;labeled+=multiplicity[sup]*multiplicity[sub];sup++;sub++}return [distinct,labeled]});
}
const shifts=Array.from({length:65},(_,i)=>i-32),table={};
for(let t=9;t<=131;t++)table[t]=eligibleFibersAtRoot(t,shifts);
const sig=JSON.stringify;
for(let t=10;t<=128;t++)if(sig(table[t])!==sig(table[t+3]))throw Error("period at "+t);
const distant=[15,120,121,122,123,124,125,197,246,333,500];
for(const t of distant){if(sig(replayFar(t,shifts))!==sig(table[t]||table[120+t%6]))throw Error("replay at "+t)}
console.log(JSON.stringify({indices:123,translations_per_index:65,comparisons:123*65,independent_indices:distant,exit:0},null,2));
