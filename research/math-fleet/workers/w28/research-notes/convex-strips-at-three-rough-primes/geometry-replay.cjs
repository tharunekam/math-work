'use strict';
function verify(){
 const must=(v,t)=>{if(!v)throw Error(t);};
 const primes=[];for(let i=2;i<=500;i++)if(primes.every(p=>i%p))primes.push(i);
 const cores=[[1,1]];for(const p of primes.filter(p=>p<=13))cores.push(...cores.map(([v,f])=>[v*p,f*(p-1)]));
 let triples=0,chords=0,above=0,below=0;const sample={};
 for(const [a,b] of [[3,4],[5,8]])for(const H of [8192,32768,131072,524288]){
  const ps=primes.filter(p=>p>13&&p>=H**0.30/1.5&&p<=1.6*H**0.35),qs=primes.filter(q=>q<=2*H**0.4),rs=primes.filter(r=>r<=3*H**0.4);
  const hits=[];for(const [v,phi] of cores)for(const r of rs){
   if(v%r===0)continue;const beta=BigInt(b*phi*(r-1)),alpha=beta-BigInt(a*v*r);if(alpha<=0n)continue;
   const pts=[];for(const p of ps){const u=BigInt(p),den=alpha*u-beta,num=beta*(u-1n);if(den<=0n||p>=r||v%p===0)continue;
    pts.push([u,num,den]);for(const q of qs){if(q<=p||q>=r||v%q===0)continue;
     const m=BigInt(v*p*q*r),j=BigInt(b)*BigInt(phi*(p-1)*(q-1)*(r-1))-BigInt(a)*m;
     must(j===den*BigInt(q)-num,'vertical difference');triples++;
     if((j<0n?-j:j)*BigInt(H)<=BigInt(b)*m){if(j<0n)below++;else if(j>0n)above++;else throw Error('attained dyadic');
      if(hits.length<2)hits.push({v,p,q,r,defect:String(j)});}
    }}
   for(let i=0;i+2<pts.length;i++){const [[u,N1,d1],[v2,N2,d2],[w,N3,d3]]=pts.slice(i,i+3);
    const lhs=(w-v2)*N1*d2*d3+(v2-u)*N3*d1*d2-(w-u)*N2*d1*d3;
    const rhs=(w-u)*alpha*beta*(beta-alpha)*(v2-u)*(w-v2);must(lhs===rhs&&lhs>0n,'chord gap');chords++;}
  }sample[a+'/'+b+':'+H]=hits;
 }
 function det(M){if(M.length===1)return M[0][0];let s=0n;for(let j=0;j<M.length;j++)s+=(j%2?-1n:1n)*M[0][j]*det(M.slice(1).map(r=>r.filter((_,k)=>k!==j)));return s;}
 let quartets=0,zero=0,nonzero=0,relations=0,products=0;
 for(const sz of [16,32,64,128,256])for(const a of [2,3,4,5]){
  const beta=BigInt(2*sz),alpha=BigInt(a),pts=[];
  for(let t=sz;t<=2*sz;t++){const p=BigInt(t),u=alpha*p-beta;if(u<=0n)continue;
   const q=(2n*beta*(p-1n)+u)/(2n*u);if(q>0n&&q<=BigInt(8*sz))pts.push([p,q]);}
  for(const step of [1,2,3,5])for(let i=0;i+3*step<pts.length;i++){
   const ps=Array.from({length:4},(_,j)=>pts[i+j*step]),M=ps.map(([p,q])=>[1n,p,q,p*q]),D4=det(M);
   must(det(M.map(([e,p,q,pq])=>[e,p,q,alpha*pq-beta*p-beta*q+beta]))===alpha*D4,'column replacement');
   quartets++;if(D4){nonzero++;continue;}zero++;
   const cs=M[0].map((_,j)=>(j%2?-1n:1n)*det(M.slice(0,3).map(r=>r.filter((_,k)=>k!==j))));
   if(cs.every(x=>x===0n))continue;relations++;
   for(const r of M)must(r.reduce((v,x,k)=>v+x*cs[k],0n)===0n,'minor relation');
   const [D,B,C,A]=cs;if(A)for(const [p,q] of ps){must((A*p+C)*(A*q+B)===B*C-A*D,'bilinear product');products++;}
  }
 }
 let families=0,solutions=0;
 for(const K of [105,315,945,3465,15015,-105,-315,-945])for(const A of [-3,-2,-1,1,2,3])for(const B of [-1,1,2])for(const C of [-2,-1,1]){
  if((B*C-K)%A)continue;const D=(B*C-K)/A,s=[],t=[];
  for(let p=-32;p<=32;p++)for(let q=-32;q<=32;q++)if(A*p*q+B*p+C*q+D===0)s.push(p+','+q);
  for(let v=-Math.abs(K);v<=Math.abs(K);v++)if(v&&K%v===0){const w=K/v;if((v-C)%A===0&&(w-B)%A===0){
   const p=(v-C)/A,q=(w-B)/A;if(Math.abs(p)<=32&&Math.abs(q)<=32)t.push(p+','+q);}}
  must(s.sort().join('|')===t.sort().join('|'),'signed divisors');families++;solutions+=s.length;
 }
 must(triples>10000&&chords>100&&above&&below&&zero&&nonzero&&products,'nonvacuous');
 return {triples,chords,below,above,quartets,zero,nonzero,relations,products,divisorFamilies:families,divisorSolutions:solutions,sample};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(),null,2));
