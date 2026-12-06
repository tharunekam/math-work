function review(data){
 const out=[];let comparisons=0;
 for(const c of data.cases){
   const primes=c.ps.flat(), roots=primes.map(p=>{for(let r=1;r<p;r++)if((r*r+1)%p===0)return r;throw Error("root")});
   function tag(a){return primes.map((p,j)=>[(a[0]+roots[j]*a[1])%p,(a[0]-roots[j]*a[1])%p].map(x=>(x+p)%p));}
   function covered(a,b){return [0,3].every(i=>[i,i+1,i+2].some(j=>a[j][0]===b[j][0]||a[j][1]===b[j][1]));}
   const A=c.A.map(tag),B=c.B.map(tag),hist=new Map();let coverage=0;
   const Akeys=new Set(c.A.map(a=>a.join(",")));
   if(Akeys.size!==c.n||new Set(c.B.map(a=>a.join(","))).size!==c.n||c.B.some(a=>Akeys.has(a.join(","))))throw Error("not disjoint");
   for(let i=0;i<c.n;i++)for(let j=0;j<c.n;j++){const a=c.A[i],b=c.B[j];const x=BigInt(a[0])-BigInt(b[0]),y=BigInt(a[1])-BigInt(b[1]),t=Number(x*x+y*y);hist.set(t,(hist.get(t)||0)+1);coverage+=Number(covered(A[i],B[j]));}
   const vals=[...hist.keys()].sort((a,b)=>a-b);if(JSON.stringify(vals)!==JSON.stringify(c.palette)||coverage!==c.coverage||Math.max(...hist.values())!==c.maxMultiplicity)throw Error("recount");
   const pair=c.closestPair.map(tag);let all=0,odd=0,check=0;for(let x=-c.R;x<=c.R;x++)for(let y=-c.R;y<=c.R;y++)if(x*x+y*y<=c.R*c.R&&!Akeys.has([x,y].join(","))){
      const z=tag([x,y]);const pass=pair.every(a=>covered(a,z));const normPass=c.closestPair.every(a=>c.ps.every(block=>block.some(p=>((a[0]-x)**2+(a[1]-y)**2)%p===0)));if(pass!==normPass)throw Error("disk mismatch");check++;
      if(pass){all++;if((x+y)%2!==0)odd++}
   }
   comparisons+=check;out.push({ps:c.ps,n:c.n,coverage,actualK:vals.length,fullDiskCommonNeighbors:all,oddDiskCommonNeighbors:odd,fullCoverImpossibleForThisAInDisk:all<c.n,physicalCandidateChecks:check});
 }
 return {cases:out,comparisons,impossible:out.filter(c=>c.fullCoverImpossibleForThisAInDisk).length}
}
console.log(JSON.stringify(review(require('./coverage-search-results.json')),null,2));
