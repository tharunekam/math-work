"use strict";
function multiply(a,b,n,mod=0){
  const v=Array(n+1).fill(0);
  for(let i=0;i<a.length&&i<=n;++i)if(a[i])for(let j=0;j<b.length&&i+j<=n;++j)if(b[j])v[i+j]+=a[i]*b[j];
  return mod?v.map(x=>(x%mod+mod)%mod):v;
}
function parity(n){
  const p=Array(n+1).fill(0);p[0]=1;
  for(let w=1;w<=9;w++)for(let i=w;i<=n;i++)p[i]^=p[i-w];return p;
}
function setup(n){
  let D=[1],H=[1];for(let w=1;w<=9;w++){let f=Array(w+1).fill(0);f[0]=1;f[w]=-1;D=multiply(D,f,D.length+w-1);if(w>1)H=multiply(H,f,H.length+w-1);}
  const p=parity(n),b=multiply(p,H,n).map(v=>((1-v)/2)&1);
  let bits=[];for(let d=1;d<=n;d++)for(let w of [0,2,3,4,5,6,7,8,9])if(w===0?p[d]:!(d%w)){
    let L=w===0?H.map((v,k)=>v%2?d+k:-1).filter(k=>k>=0):Array.from({length:w},(_,i)=>d+i);
    let ts=new Set;for(let k of L)for(let u of[k,k+1])ts.has(u)?ts.delete(u):ts.add(u);
    bits.push({d,w,L:new Set(L),t:[...ts]});
  }
  return {n,D,H,p,b,bits};
}
function direct(A,x){
  const {n,D,p,b,bits}=A,alloc=Array.from({length:10},()=>new Uint8Array(n+1));alloc[1].set(b);const c=p.slice();
  for(let i=0;i<bits.length;i++)if(x[i]){const z=bits[i];for(let k of z.L)if(k<=n)alloc[1][k]^=1;if(z.w)alloc[z.w][z.d]=1;else c[z.d]=-1;}
  let num=[1];for(let w=1;w<=9;w++){let f=Array(n+1).fill(0);f[0]=1;for(let k=1;k<=n;k++)f[k]=-2*(alloc[w][k]-(alloc[w][k-w]||0));num=multiply(num,f,n,8);}
  let dc=multiply(D,c,n,8);return num.map((v,k)=>{let e=(v-dc[k])&7;if(e%4)throw Error("first lift");return e/4;});
}
function polar(A,i,j,lambda){
  let a=A.bits[i],b=A.bits[j],v=0;for(let x of a.L)if(b.L.has(x))v^=(lambda[x]||0)^(lambda[x+1]||0);
  if(a.w!==b.w)for(let x of a.t)for(let y of b.t)v^=lambda[x+y]||0;return v;
}
function character(A,lambda){
  const m=A.bits.length,idx=Array.from({length:m},(_,i)=>1n<<BigInt(i)),row=Array(m).fill(0n),xx=new Uint8Array(m);
  const dot=v=>v.reduce((a,x,n)=>a^(x&(lambda[n]||0)),0);let c=dot(direct(A,xx)),ell=0n;
  for(let i=0;i<m;i++){xx[i]=1;if(dot(direct(A,xx))!==c)ell|=idx[i];xx[i]=0;for(let j=0;j<i;j++)if(polar(A,i,j,lambda)){row[i]|=idx[j];row[j]|=idx[i];}}
  let rank=0;
  for(let i=0;i<m;i++){if(!row[i])continue;let j=i+1;while(j<m&&!(row[i]&idx[j]))j++;if(j===m)throw Error("elimination partner");
    const a=row[i]^idx[j],b=row[j]^idx[i],v=!!(ell&idx[i]),w=!!(ell&idx[j]);if(v&&w)c^=1;
    ell&=~(idx[i]|idx[j]);ell^=a&b;if(v)ell^=b;if(w)ell^=a;
    for(let k=i+1;k<m;k++)if(k!==j){const u=!!(a&idx[k]),t=!!(b&idx[k]);if(u)row[k]^=idx[i]^b;if(t)row[k]^=idx[j]^a;}row[i]=row[j]=0n;rank+=2;
  }
  return {rank,sign:ell?0:c?-1:1};
}
function verify(){
  let seed=8173;function bit(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed>>>29&1;}
  const A=setup(72),m=A.bits.length;let pairTests=0,rowTests=0;
  for(let it=0;it<60;it++){const x=Uint8Array.from({length:m},bit),q=direct(A,x);let i=(17+it*31)%m,j=(5+it*37)%m;if(i===j)j=(j+1)%m;
    x[i]^=1;const qi=direct(A,x);x[j]^=1;const qij=direct(A,x);x[i]^=1;const qj=direct(A,x);let lam=new Uint8Array(A.n+1);
    for(let n=1;n<=A.n;n++){lam[n]=1;if((q[n]^qi[n]^qj[n]^qij[n])!==polar(A,i,j,lam))throw Error("mixed term");lam[n]=0;pairTests++;}
  }
  for(let w=2;w<=9;w++){const base=Array.from({length:83},bit).map(v=>1-2*v),b=Array.from({length:83},bit);base[0]=1;b[0]=0;
    for(let n=0;w*n<=72;n++)for(let r=0;r<w&&w*n+r<=72;r++){let diff=0,rhs=n%2?0:b[n/2];for(let i=0;i<=n;i++){const j=n-i,u=base[w*i+r],v=base[w*j+r];diff+=u*((1-2*b[i])*(1-2*b[j])-1);if(u===v)rhs^=b[i];}if(diff%4||(diff/4&1)!==rhs)throw Error("one-row inverse");rowTests++;}
  }
  let n=100,A100=setup(n),l=new Uint8Array(n+1);l[n]=1;let single=character(A100,l);if(single.rank!==192||single.sign!==1)throw Error("degree 100");return {mixed_coefficient_checks:pairTests,one_row_checks:rowTests,degree_100:single};
}
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
module.exports={multiply,parity,setup,direct,polar,character,verify};