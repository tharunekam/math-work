function candidateKernels(cap) {
  const primes=[];
  for(let n=3;n<=Math.floor(cap/(2*3*5*7*11*13*17));n+=2){
    let prime=true;for(const p of primes){if(p*p>n)break;if(n%p===0){prime=false;break}}if(prime)primes.push(n);
  }
  const sets=[];
  function visit(from,m,ps){
    if(ps.length>=7)sets.push({m,ps:[...ps]});
    for(let j=from;j<primes.length;j++){
      let smallestPossible=m*primes[j];
      for(let d=1;d<7-ps.length;d++){if(j+d>=primes.length){smallestPossible=Infinity;break}smallestPossible*=primes[j+d]}
      if(smallestPossible>cap)break;
      ps.push(primes[j]);visit(j+1,m*primes[j],ps);ps.pop();
    }
  }
  visit(0,2,[]);return sets.sort((a,b)=>a.m-b.m);
}

const {independentRadicalDecision}=require("./independent-radical-decision.cjs");
const all=candidateKernels(4119222030), blocks=[];
for(let start=0;start<all.length;start+=10000){
  const batch=all.slice(start,start+10000),r=independentRadicalDecision(batch,1);
  blocks.push({first:batch[0].m,last:batch.at(-1).m,sample:r.sample,radicals:r.radicals,nodes:r.nodes,possible:r.possible});
}
console.log(JSON.stringify({complete:true,radicals:all.length,coverage:blocks,possible:blocks.flatMap(b=>b.possible),nodes:blocks.reduce((a,b)=>a+b.nodes,0)},null,2));
