// Exact integer quadratic-field replay; no floating point arithmetic.
function replay(){
 let placements=0, pairLabels=0, comparisons=0, zeroLabels=0, divisibilities=0, rejected=0;
 const ds=[2n,3n,5n,6n,7n,10n,11n,13n];
 for(const d of ds){
  const add=([a,b],[c,e])=>[a+c,b+e], neg=([a,b])=>[-a,-b], sub=(a,b)=>add(a,neg(b));
  const mul=([a,b],[c,e])=>[a*c+d*b*e,a*e+b*c];
  const sq=a=>mul(a,a);
  const sign=([a,b])=>{
   if(a===0n) return b===0n?0:b>0n?1:-1;
   if(b===0n||(a>0n)===(b>0n)) return a>0n?1:-1;
   const delta=a*a-d*b*b;
   if(delta===0n) throw Error("unexpected rational root");
   return (delta>0n)===(a>0n)?1:-1;
  };
  for(const emb of [-1n,1n])for(let a=-3n;a<=3n;a++)for(let b=-2n;b<=2n;b++){
   const H=[a,b*emb], norm=a*a-d*b*b;
   if(norm===0n){rejected++;continue}
   const conj=[a,-b*emb];
   for(let seed=0;seed<9;seed++){
    const t=BigInt(seed);
    const P=Array.from({length:5},(_,i)=>{const k=BigInt(i);return [[k+t,emb*(k%2n)],[k*k-t,emb*((k+t)%3n)]]});
    const N=P.map(p=>p.map(x=>mul(x,conj)));
    const L=[], M=[];
    for(let i=0;i<5;i++)for(let j=0;j<5;j++){
     const calc=A=>add(sq(sub(A[i][0],A[j][0])),sq(sub(A[i][1],A[j][1])));
     const orig=calc(P), physical=calc(N), scale=sq(conj);
     if(sign(sub(physical,mul(orig,scale)))!==0)throw Error("scale identity");
     if(sign(physical)===0)zeroLabels++;
     L.push(orig);M.push(physical);pairLabels++;
    }
    for(let i=0;i<L.length;i++)for(let j=0;j<L.length;j++){
      if(sign(sub(L[i],L[j]))!==sign(sub(M[i],M[j])))throw Error("profile mismatch");
      comparisons++;
    }
    // Evaluate h*(u-v) = (X^2-d)*q on the selected root, using an
    // explicit coefficient polynomial difference equal to the right side.
    const z=[0n,emb], f=sub(sq(z),[d,0n]), q=[t+1n,emb];
    if(sign(mul(q,f))!==0||sign(mul(H,mul(q,f)))!==0)throw Error("divisibility");
    divisibilities++;placements++;
   }
  }
 }
 return {placements,pairLabels,comparisons,zeroLabels,divisibilities,rejected};
}
console.log(JSON.stringify(replay(),null,2));
