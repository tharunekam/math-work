'use strict';
function symmetricAngles(atoms,F,boxes){
 const cs=[[2n],[0n,1n]],ints=(a,b)=>b?ints(b,a%b):Math.abs(a);for(let n=2;n<=80;n++)cs.push(F.sub(F.shift(cs.at(-1),1),cs.at(-2)));
 const result=[];
 for(const [index,row] of atoms.entries()){
  const f=row.f.split(',').map(BigInt),r=boxes(f,F,104),roots=r.boxes.map((iv,i)=>({iv,i})).filter(t=>t.iv[0]>-2n*r.S&&t.iv[1]<2n*r.S);if(!roots.length)continue;
  const n=cs.findIndex((s,j)=>j>=3&&F.gcd(F.sub(s,[2n]),f).length===f.length);
  if(n>0){let lift=[],basis=[1n];for(let k=0;k<f.length;k++){lift=F.add(lift,F.shift(basis.map(c=>c*f[k]),f.length-1-k));basis=F.mul(basis,[1n,0n,1n]);}if(F.prim(lift).join()!==F.phi(n).join())throw Error('primitive lift failed');
   const ks=Array.from({length:Math.floor(n/2)},(_,i)=>i+1).filter(k=>ints(n,k)===1).reverse();
   if(ks.length!==roots.length||F.phi(n).length!==2*(f.length-1)+1||roots.length!==f.length-1)throw Error('trace does not consist of the primitive order');
   for(const [j,q] of roots.entries())result.push({index,root:q.i,x:q.iv,phase:[ks[j],n,0,0],triples:row.triples});
  }else if(row.f==='-1,2,1'&&roots.length===1){result.push({index,root:roots[0].i,x:roots[0].iv,phase:[0,1,1,0],triples:row.triples});}
  else if(row.f==='-11,0,3'&&roots.length===2&&roots[0].iv[1]<0n&&roots[1].iv[0]>0n){result.push({index,root:roots[0].i,x:roots[0].iv,phase:[1,2,0,-1],triples:row.triples},{index,root:roots[1].i,x:roots[1].iv,phase:[0,1,0,1],triples:row.triples});}
  else throw Error('unhandled real trace '+row.f);
 }
 return result;
}
function characterRing(a,b,F){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),N=a[1]*b[1]/gcd(a[1],b[1]),phi=F.phi(N),d=phi.length-1,mod=x=>(x%N+N)%N;
 function phase(i,j){return [mod(i*a[0]*(N/a[1])+j*b[0]*(N/b[1])),i*a[2]+j*b[2],i*a[3]+j*b[3]];}
 function zero(h){const p=phase(...h);return p.every(x=>x===0);}
 function vanishes(eq,K){
  const table=new Map();for(const [key,c] of eq){const [i,j]=K.unpack(key),[k,l,m]=phase(i,j),id=l+','+m;if(!table.has(id))table.set(id,Array(N).fill(0n));table.get(id)[k]+=c;}
  for(const v of table.values()){for(let i=N-1;i>=d;i--){const t=v[i];if(t)for(let j=0;j<d;j++)v[i-d+j]-=t*phi[j];}if(v.slice(0,d).some(Boolean))return false;}return true;
 }
 function collides(H){for(const h of H)if(zero(h))return true;for(let i=0;i<H.length;i++)for(let j=0;j<i;j++)for(const s of [-1,1])if(zero(H[i].map((x,k)=>x+s*H[j][k])))return true;return false;}
 return {N,collides,vanishes};
}
module.exports={symmetricAngles,characterRing};
