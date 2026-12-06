"use strict";
function context(n){
 const size=2**n,pop=new Uint8Array(size),dp=new Float64Array(size),mat=new Float64Array(n*n);for(let i=1;i<size;i++)pop[i]=1+pop[i&(i-1)];
 return function permanent(a){
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)mat[n*i+j]=i===j?0:a[Math.abs(i-j)-1];
  dp[0]=1;for(let u=1;u<size;u++){let v=0;const r=(pop[u]-1)*n;for(let bits=u;bits;bits&=bits-1){const t=bits&-bits;v+=mat[r+31-Math.clz32(t)]*dp[u^t];}dp[u]=v;}return dp[size-1];
 };
}
function each(d,emit){const p=Array(d).fill(0);function walk(j,used){if(j===d){emit(p);return;}for(let q=1;q<=d;q++)if(!(used>>q&1)){p[j]=q;walk(j+1,used|1<<q);}}walk(0,0);}
function audit(n){
 const per=context(n),key=a=>a.reduce((v,z)=>n*v+z,0),M=new Map();let max=0;each(n-1,a=>{const v=per(a);max=Math.max(max,v);M.set(key(a),v);});
 let negatives=0,ties=0,comparisons=0,min=Infinity,first=null;each(n-1,a=>{const v=M.get(key(a));for(let i=0;i<n-2;i++)if(a[i]>a[i+1]){
  comparisons++;const p=a.slice();[p[i],p[i+1]]=[p[i+1],p[i]];const d=v-M.get(key(p));min=Math.min(min,d);if(d<0){negatives++;if(!first)first={a:a.slice(),i,d};}if(d===0)ties++;
 }});return {n,orders:M.size,comparisons,negatives,ties,min,max,first};
}
module.exports={context,each,audit};
if (require.main === module) console.log(JSON.stringify(audit(Number(process.argv[2]))));
