function radialBudgetExperiment() {
 const families=[[[5,13,17],[29,37,41]],[[5,13,17],[101,109,113]],[[5,13],[29,37]],[[5,13],[17,29],[37,41]],[[5,13,17],[29,37,41],[101,109,113]]];
 const out=[];
 for(let blocks of families){
  let R=64,V=[];for(let x=1;x<=R;x++)for(let y=0;y<=R;y++)if(x*x+y*y<=R*R)V.push([x,y,x*x+y*y]);
  let primes=[...new Set(blocks.flat())],masks=Array.from({length:4*R*R+1},(_,d)=>d>0?primes.reduce((m,p,i)=>m|(d%p===0?1<<i:0),0):0);
  let BM=blocks.map(B=>B.reduce((m,p)=>m|(1<<primes.indexOf(p)),0));
  let total=0,radial=0,sharp=0,full=0,certificate=0n,extra=0,primitiveEdges=0;
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
  for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++){
   total++;let [x,y,A]=V[i],[u,v,B]=V[j],S=A+B,T=A*A+B*B;
   // Necessary: a prime of each block divides S or T.
   let radialOk=blocks.every(P=>P.some(p=>S%p===0||T%p===0));
   if(radialOk)radial++;
   // For 2-prime blocks: either a prime divides both radii,
   // or the two primes both divide S or both divide T.
   let sharpOk=radialOk&&blocks.every(P=>P.length!==2||P.some(p=>A%p===0&&B%p===0)||P.every(p=>S%p===0)||P.every(p=>T%p===0));
   if(sharpOk)sharp++;
   let a=2*(x*u+y*v),b=2*(x*v-y*u),D=[S-a,S+a,S-b,S+b],ms=D.map(d=>masks[d]);
   if(!BM.every(M=>ms.every(m=>(m&M)!==0)))continue;
   full++;if(!radialOk||!sharpOk)throw Error("necessary criterion false");
   if(D.reduce(gcd,0)===1)primitiveEdges++;
   let prod=1n;
   for(let P of blocks){
    let ps=P.filter(p=>D.filter(d=>d%p===0).length>=2);if(!ps.length)throw Error("pigeonhole");
    for(let p of ps){
     if(S%p!==0&&T%p!==0)throw Error("radial identity");
     if(D.filter(d=>d%p===0).length>=3&&(A%p!==0||B%p!==0))throw Error("triple identity");
    }
    prod*=BigInt(ps[0]);
   }
   if(BigInt(S)*BigInt(T)%prod!==0n)throw Error("product divides");
   if(prod>certificate)certificate=prod;
  }
  out.push({blocks,R,orbits:V.length,total,radial,sharp,full,primitiveEdges,maxSelectedRadialDivisor:certificate.toString(),radialFalsePositives:radial-full,sharpFalsePositives:sharp-full});
 }
 return out;
}
console.log(JSON.stringify(radialBudgetExperiment(),null,2));
