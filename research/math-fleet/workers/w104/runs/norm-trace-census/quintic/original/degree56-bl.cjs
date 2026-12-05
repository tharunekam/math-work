'use strict';
function work56(){
const m=28,q=2**m,mask=q-1,mod=q+9,exp=1+2**7+2**14,quota=2**20;
function mul(x,y){let r=0;while(y){if(y&1)r^=x;y>>>=1;x*=2;if(x>=q)x^=mod}return r}
function pow(x,e){let r=1;while(e){if(e%2)r=mul(r,x);x=mul(x,x);e=Math.floor(e/2)}return r}
function gfrob(x,j){for(let i=0;i<j;i++)x=mul(x,x);return x}
function linear(fn){let tabs=Array.from({length:4},()=>new Uint32Array(256));for(let j=0;j<4;j++)for(let i=1;i<256;i++){let b=31-Math.clz32(i&-i),z=2**(8*j+b);tabs[j][i]=tabs[j][i&(i-1)]^(z<q?fn(z):0)}return x=>tabs[0][x&255]^tabs[1][(x>>>8)&255]^tabs[2][(x>>>16)&255]^tabs[3][(x>>>24)&255]}
const F=linear(x=>gfrob(x,7)),Fr2=linear(x=>gfrob(x,14)),Tr=linear(a=>{let t=0;for(let i=0;i<m;i++){t^=a;a=mul(a,a)}if(t>1)throw Error('trace');return t});
let eta=1;while(!Tr(eta))eta*=2;let piv=new Map();function reduce(z,c){for(let i=m-1;i>=0;i--){let v=piv.get(i);if((z&(1<<i))&&v){z^=v[0];c^=v[1]}}return [z,c]}
for(let i=0;i<m;i++){let e=2**i,[z,c]=reduce(mul(e,e)^e,e);if(z)piv.set(31-Math.clz32(z),[z,c])}
function bl(x){return mul(mul(x,F(x)),Fr2(x))}
function inv(a,m){let r=m,s=a,t=0n,u=1n;while(s){let k=r/s;[r,s]=[s,r-k*s];[t,u]=[u,t-k*u]}return [r,(t%m+m)%m]}
let rows=[],todo=[];for(let i=0;i<m;i++){let b=Number((BigInt(exp)<<BigInt(i))%BigInt(mask)),h=Number((BigInt(b-1)*BigInt(q/2))%BigInt(mask));let [g,hi]=inv(BigInt(h),BigInt(mask));let row={rotation:i,base:b,h,gcd:Number(g)};rows.push(row);if(g===1n)todo.push([row,Number(hi)])}
let seen=new Map(),state=104,count=0,collisions=0;
for(let i=0;i<quota&&todo.length;i++){count=i+1;state=(Math.imul(state,1664525)+1013904223)>>>0;let x=2*(state%(q/2)),y=bl(x)^bl(x+1),z=seen.get(y);if(z==null){seen.set(y,x);continue}if(x===z)throw Error('repeat');collisions++;
todo=todo.filter(([row,hi])=>{let v=gfrob(y,row.rotation),n=pow(v,hi);if(!Tr(n))return true;let [res,a]=reduce(n^eta,0);if(res)throw Error('AS');let N=BigInt(q),M=N*N-1n,base=BigInt(row.base),d=base+(N-1n)*(((1n-base)*(N/2n)%(N+1n)+N+1n)%(N+1n));row.original={exponent:String(d),output:v,inputs:[z,z+1,x,x+1,String(N+BigInt(a)),String(N+BigInt(a^1))].map(String)};return false})}
if(todo.length)throw Error('unresolved');return {ambient_degree:56,ground_degree:28,base_modulus:mod,eta,bracken_leander:exp,candidate_rotations:rows.length,direct_six:rows.filter(v=>v.original).length,noncoprime_exclusions:rows.filter(v=>!v.original).length,ground_pairs_sampled:count,doubled_outputs:collisions,rows}}
console.log(JSON.stringify(work56(),null,2));
