function buildGeometryKeys(root){
 const m=BigInt(root),C=m*m,limit=C+27n,upper=C+25n,low=3n,f=[0n,1n];
 while(f.at(-1)<=4n*limit)f.push(f.at(-1)+f.at(-2));
 const rows=new Map,axis=new Set,all=new Map;
 for(let h of [3,11,27])for(let j=2;f[j]*f[j]<limit;j++)for(let i=2;f[i]+f[j]**2n<=limit;i++){
  const u=f[i]+f[j]**2n,p=C+BigInt(h)-u;
  if(p<low||(p&1n)===0n||!((f[i]&1n)||(f[j]&1n)))continue;
  rows.set(p,(rows.get(p)||0)|({3:1,11:2,27:4}[h]));
 }
 for(let family=0;family<2;family++){
  const seq=family?f.map(x=>x*x):f;
  for(let j=3;j<seq.length&&seq[j]-seq[j-1]<=limit;j++)for(let i=j-1;i>=2;i--){
   const d=seq[j]-seq[i];if(d>limit)break;
   if((d&1n)!==0n)continue;
   if(C-d>=low)axis.add(C-d);
   if(C+d<=upper)axis.add(C+d);
  }
 }
 for(const p of axis)all.set(p,0);all.set(C,0);
 for(const [p,mask]of rows)if(!axis.has(p)&&p!==C)all.set(p,mask===1?1:mask===2?2:mask===4?3:0);
 const bad=[...rows].filter(([p,h])=>all.get(p)===0&&p!==C).map(([p])=>p);
 const last=f.findIndex(x=>x>limit),jlast=f.findIndex(x=>x*x>limit);return{C,upper,f,rows,axis,all,bad,ordinary_cut:last,square_cut:jlast};
}
function buildOwnerHash(keys){
 const input=[...keys],E=input.length;const primes=[1000000007,1000000009,998244353].map(BigInt);
 const residues=primes.map(p=>Uint32Array.from(input,([u])=>Number(u%p)));
 for(let seed=1;seed<=48;seed++){
  const M=Math.ceil(E*1.34/3),V=3*M,A=[61489+2*seed,163841+6*seed,327673+14*seed],
        B=[8123*seed,36383*seed,12757*seed],P=primes.map(Number);
  const loc=residues.map((rs,j)=>Uint32Array.from(rs,v=>j*M+((v*A[j]+B[j])%P[j])%M));
  const deg=new Uint32Array(V),edges=new Uint32Array(V);
  for(let i=0;i<E;i++)for(let j=0;j<3;j++){let v=loc[j][i];deg[v]++;edges[v]^=i}
  const queue=[];for(let v=0;v<V;v++)if(deg[v]===1)queue.push(v);
  const order=[],vertex=[];
  for(let t=0;t<queue.length;t++){const v=queue[t];if(deg[v]!==1)continue;let e=edges[v];order.push(e);vertex.push(v);
   for(let j=0;j<3;j++){let u=loc[j][e];deg[u]--;edges[u]^=e;if(deg[u]===1)queue.push(u)}}
  if(order.length!==E)continue;
  const val=new Uint8Array(V);
  for(let t=E-1;t>=0;t--){let e=order[t],v=vertex[t];val[v]=input[e][1]^val[loc[0][e]]^val[loc[1][e]]^val[loc[2][e]]}
  for(let e=0;e<E;e++)if((val[loc[0][e]]^val[loc[1][e]]^val[loc[2][e]])!==input[e][1])throw Error("incorrect exact owner");
  const chunks=[];for(let i=0;i<V;i+=256){let w=0n;for(let j=Math.min(i+256,V)-1;j>=i;j--)w=w*4n+BigInt(val[j]);chunks.push("0x"+w.toString(16))}
  return{E,V,M,P,A,B,seed,chunks}
 }throw Error("no completely peeled trial");
}
module.exports={buildGeometryKeys,buildOwnerHash};
