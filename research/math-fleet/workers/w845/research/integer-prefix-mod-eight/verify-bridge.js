"use strict";
function verify(data,seed){
 const N=data.N,p=7340033,g=3;let M=1;while(M<2*(N+1))M*=2;if((p-1)%M)throw Error("NTT range");
 function power(x,n){let r=1;while(n){if(n%2)r=r*x%p;x=x*x%p;n=Math.floor(n/2);}return r;}
 function transform(a,inv){for(let i=1,j=0;i<M;i++){let k=M>>1;for(;j&k;k>>=1)j^=k;j^=k;if(j>i){let v=a[i];a[i]=a[j];a[j]=v;}}
 for(let len=2;len<=M;len*=2){let w=power(g,(p-1)/len);if(inv)w=power(w,p-2);for(let i=0;i<M;i+=len){let h=1;for(let j=i;j<i+len/2;j++){let u=a[j],v=h*a[j+len/2]%p;a[j]=(u+v)%p;a[j+len/2]=(u-v+p)%p;h=h*w%p;}}}if(inv){let u=power(M,p-2);for(let i=0;i<M;i++)a[i]=a[i]*u%p;}}
 const out=new Uint8Array(N+1);out[0]=1;let counts=[0,0,0],neg=0;
 for(let w=1;w<=9;w++){let A=new Float64Array(M),B=new Float64Array(M);A.set(out);B[0]=1;let rows=data.negative_nibbles[w-1],l=Math.floor(N/w);if(rows.length!==Math.ceil(l/4)||!/^[0-9a-f]+$/.test(rows))throw Error("row length");
 let prefix=seed.rows[w-1];for(let j=1;j<=l;j++){let b=(parseInt(rows[(j-1)>>2],16)>>(j-1&3))&1;if(j<=prefix.length&&b!==Number(prefix[j-1]==="-"))throw Error("record changed");B[j*w]=b?7:1;neg+=b;}
 if(49*(l+1)>=p)throw Error("modular convolution ambiguity");transform(A,false);transform(B,false);for(let i=0;i<M;i++)A[i]=A[i]*B[i]%p;transform(A,true);for(let d=0;d<=N;d++)out[d]=A[d]&7;}
 for(let i=0;i<=N;i++){let v=out[i];if(v!==0&&v!==1&&v!==7)throw Error("bad coefficient "+i+" = "+v);if(i<=136&&v!==((seed.coefficients[i]+8)&7))throw Error("prefix output");counts[v===7?2:v]++;}
 return{exact_integer_seed:136,modulo:8,through:N,counts_0_1_minus1:counts,negative_raw_signs:neg,NTT_prime:p,NTT_length:M};}
if(require.main===module){const f=require("fs");console.log(JSON.stringify(verify(...process.argv.slice(2).map(p=>JSON.parse(f.readFileSync(p,"utf8")))),null,2));}
module.exports={verify};