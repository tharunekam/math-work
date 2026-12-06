'use strict';
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function fromTree(t){
 const f=[],leaves=[];let p=0;
 function read(){
  if(t[p]!=='('){const w=Number(t[p++]);if(!(w>=1&&w<=9))throw Error('leaf');leaves.push(w);return w;}
  p++;const a=read();if(t[p++]!==',')throw Error('comma');const b=read();if(t[p++]!==')')throw Error('close');
  const L=a/gcd(a,b)*b;for(const w of [a,b])if(w<L)f.push([w,L/w]);return 2*L;
 }
 const W=read();if(p!==t.length||new Set(leaves).size!==leaves.length)throw Error('tree');
 return {W,f};
}
// H(X) is the all-plus block product, computed by sliding each finite sum.
// Let h_i=H/S_i mod 2 for S_i=1+X^w+... . At even-parity n, the
// required linear equation is sum h_i[n-jw] b_{i,j} = H[n]/2 mod 2.
// A complete contradiction certificate consists of the degrees of equations
// whose XOR is 1=0, and can be checked without Gaussian elimination.
function linear(factors,N,prove=false){
 let all=new Uint8Array(N+1);all[0]=1;
 for(const [w,len] of factors){
  const next=new Uint8Array(N+1);for(let n=0;n<=N;n++)next[n]=(all[n]+(n>=w?next[n-w]:0)-(n>=len*w?all[n-len*w]:0))&3;
  all=next;
 }
 const rows=Array.from(all,v=>BigInt(v>>1));let off=1;
 for(const [w,len] of factors){
  const m=Math.min(len-1,Math.floor(N/w));if(m===0)continue;
  const q=new Uint8Array(N+1),win=Array(w).fill(0n),lim=(1n<<BigInt(m))-1n,shift=BigInt(off);off+=m;
  for(let n=0;n<=N;n++){
   q[n]=(all[n]^(n>=w?all[n-w]:0)^(n>=len*w?q[n-len*w]:0))&1;
   if(n<w)continue;const j=n%w;win[j]=((win[j]<<1n)|BigInt(q[n-w]))&lim;
   if(!(all[n]&1))rows[n]^=(win[j]<<shift);
  }
 }
 const piv=new Map(),why=prove?new Map():null;
 for(let n=0;n<=N;n++)if(!(all[n]&1)){
  let v=rows[n],proof=prove?1n<<BigInt(n):0n;
  while(v>1n){const z=v>>1n,p=z&-z,b=piv.get(p);if(b===undefined){piv.set(p,v);if(prove)why.set(p,proof);break;}v^=b;if(prove)proof^=why.get(p);}
  if(v===1n){
   const o={N,unknowns:off-1,rank:piv.size,contradiction:n};
   if(prove){o.degrees=[];let audit=0n;for(let k=0;k<=n;k++)if(proof>>BigInt(k)&1n){o.degrees.push(k);audit^=rows[k];}if(audit!==1n)throw Error('failed parity certificate');}
   return o;
  }
 }
 return {N,unknowns:off-1,rank:piv.size,free:off-1-piv.size};
}
module.exports={fromTree,linear};