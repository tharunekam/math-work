"use strict";
function residue(a,n){a%=n;return a<0n?a+n:a;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a<0n?-a:a;}
function inverse(a,n){let u=1n,v=0n,x=residue(a,n),y=n;while(y){const q=x/y;[x,y]=[y,x%y];[u,v]=[v,u-q*v];}if(x!==1n)throw Error("nonunit interpolation denominator "+x);return residue(u,n);}
function batchInverse(values,n){
 const prefix=[1n];for(const x of values)prefix.push(prefix[prefix.length-1]*x%n);
 let t=inverse(prefix[prefix.length-1],n);const out=Array(values.length);
 for(let i=out.length-1;i>=0;i--){out[i]=t*prefix[i]%n;t=t*values[i]%n;}return out;
}
function convolutionWindow(a,b,offset,count,n){
 const width=Math.ceil((2*n.toString(2).length+Math.ceil(Math.log2(Math.min(a.length,b.length)))+1)/4);
 const encode=z=>BigInt("0x"+z.map(v=>v.toString(16).padStart(width,"0")).reverse().join(""));
 const digits=(encode(a)*encode(b)).toString(16);
 const take=j=>{const end=digits.length-j*width;if(end<=0)return 0n;return BigInt("0x"+digits.slice(Math.max(0,end-width),end))%n;};
 return Array.from({length:count},(_,j)=>take(offset+j));
}
function shifted(values,start,count,n){
 if(!count)return [];
 const m=values.length-1,fact=[1n];for(let i=1;i<=m;i++)fact.push(fact[i-1]*BigInt(i)%n);
 const invF=Array(m+1);invF[m]=inverse(fact[m],n);for(let i=m;i;i--)invF[i-1]=invF[i]*BigInt(i)%n;
 const weighted=values.map((v,i)=>residue(v*invF[i]*invF[m-i]*(1n-2n*BigInt((m-i)%2)),n));
 const passing=Array.from({length:m+count},(_,i)=>residue(start+BigInt(i-m),n)),rec=batchInverse(passing,n);
 const dots=convolutionWindow(weighted,rec,m,count,n);let prod=1n;for(let i=0;i<=m;i++)prod=prod*passing[i]%n;
 for(let j=0;j<count;j++){dots[j]=dots[j]*prod%n;if(j+1<count)prod=prod*rec[j]%n*passing[j+m+1]%n;}return dots;
}
function blockProducts(K,step,n){
 if((K&(K-1))||K<2)throw Error("power of two");
 const k=BigInt(K),iv=inverse(k,n);let a=[(1n+step)%n,(1n+step*(k+1n))%n];
 for(let m=1;m<K;m*=2){const extended=a.concat(shifted(a,BigInt(m+1),m,n)),fractional=shifted(a,BigInt(m)*iv%n,2*m+1,n);
  a=extended.map((v,j)=>v*fractional[j]%n);}
 return a.slice(0,K);
}
function trialFactors(x){const z=[];let v=x;for(let p=2;p*p<=v;p+=(p===2?1:2)){if(v%p===0){z.push(p);while(v%p===0)v/=p;}}if(v>1)z.push(v);return z;}
function screenProgression(row,K){
 const initial=BigInt(row.residual),step=2n*BigInt(row.order),end=BigInt(K)**2n;
 if(initial===1n)return {order:row.order,core:row.core,mode:row.mode,K,initial:"1",hits:[],residual:"1",cap:0};
 if(end*step+1n>BigInt(Number.MAX_SAFE_INTEGER))throw Error("candidate exact range");
 const blocks=blockProducts(K,step,initial),prodRange=(a,b,n)=>{let z=1n;for(let i=a;i<b;i++)z=z*blocks[i]%n;return z;};
 const force=new Set([0,1,2,K-1,Math.floor(K/2),Math.floor(K/3),Math.floor(K/7),Math.floor(2*K/3)]);
 const total=prodRange(0,K,initial),hits=[];let residual=initial;
 while(gcd(total,residual)!==1n){let a=0,b=K;while(b-a>1){const mid=(a+b)>>1;if(gcd(prodRange(a,mid,residual),residual)>1n)b=mid;else a=mid;}
  force.add(a);const before=residual;
  for(let i=0;i<K;i++){const v=1n+step*(BigInt(a*K+i)+1n),d=gcd(v,residual);if(d===1n)continue;
   for(const p of trialFactors(Number(d))){const z=BigInt(p);if((z-1n)%step||![1,4].includes(p%5))throw Error("unexpected primitive prime");let e=0;while(residual%z===0n){residual/=z;e++;}if(e)hits.push([p,e]);}
  }if(residual===before)throw Error("factor isolation");}
 for(const j of force){let x=1n;for(let i=1;i<=K;i++)x=x*(1n+step*BigInt(j*K+i))%initial;if(x!==blocks[j])throw Error("direct block mismatch");}
 let cap=0,v=1n,next=1n+step*(end+1n);while(v*next<=residual){v*=next;cap++;}
 hits.sort((a,b)=>a[0]-b[0]);if(hits.reduce((v,[p,e])=>v*BigInt(p)**BigInt(e),residual)!==initial)throw Error("reconstruction");
 return {order:row.order,core:row.core,mode:row.mode,K,initial:String(initial),end_multiplier:String(end),
 product_mod_initial:String(total),gcd_after:String(gcd(total,residual)),direct_blocks:[...force].sort((a,b)=>a-b),hits,residual:String(residual),cap};
}
module.exports={blockProducts,screenProgression};
