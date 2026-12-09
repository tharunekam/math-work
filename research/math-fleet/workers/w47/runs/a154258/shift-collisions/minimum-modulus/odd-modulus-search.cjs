const { packedCoverScan } = require("./packed-cover-scan.cjs");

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

function checkFullOrbit(row) {
  const fperiod=p=>{let x=0,y=1;for(let k=1;k<=6*p*p;k++){const z=(x+y)%p;x=y;y=z;if(x===0&&y===1)return k}throw Error("period not found")};
  const gcd=(x,y)=>y?gcd(y,x%y):x;
  const coords=[[2,row.parity],...row.chosen],P=coords.map(([p])=>fperiod(p)).reduce((x,y)=>x/gcd(x,y)*y,3);
  const f=coords.map(([p])=>{const v=[0,1];for(let i=2;i<=2*(P+6);i++)v.push((v[i-1]+v[i-2])%p);return v});
  let tested=0,unit=null,exception=null;
  function test(family,t,ds){
    tested++;
    if(!coords.some(([p,r],j)=>ds[j]===r) && !unit)unit={family,t,shiftResidues:ds};
    if(!exception)for(const [q] of coords)if(q!==2&&coords.every(([p,r],j)=>(ds[j]+q)%p===r)){exception={family,t,prime:q};break}
  }
  for(let t=6;t<6+P;t++)for(const name of t%3===1?["A","B"]:["A"])test(name,t,coords.map(([p],j)=>(f[j][2*t-(name==="A"?1:3)]+f[j][t]**2)%p));
  for(const d of [9,14,17,22,30,59])test("small",d,coords.map(([p])=>d%p));
  let residue=0,modulus=1;for(const [p,r] of coords){while(residue%p!==r)residue+=modulus;modulus*=p}
  return {residue,modulus,coords,period:P,tested,unit,exception};
}
const ceiling=Number(process.argv[2]??4119222030);
const after=Number(process.argv[3]??179096610);
const kernels=candidateKernels(ceiling).filter(x=>x.m>after);
let best=ceiling,checked=0,validated=[],primePowerCandidates=[],finiteMatches=[];
for(let start=0;start<kernels.length;start+=450){
  const batch=kernels.slice(start,start+450).filter(x=>x.m<=best);
  if(!batch.length)break;
  const result=packedCoverScan(batch,1);
  checked+=batch.length;
  for(const kernel of result.found){
    for(const chosen of kernel.solutions){
      const row=checkFullOrbit({parity:1,chosen});
      if(!row.unit&&!row.exception){best=Math.min(best,row.modulus);validated.push(row)}
      if(!row.unit&&row.exception)primePowerCandidates.push(row);
      finiteMatches.push({radical:kernel.m,chosen,unit:row.unit,exception:row.exception});
    }
  }
  process.stderr.write(JSON.stringify({checked,through:batch.at(-1).m,best,validated:validated.length,possibleLifts:primePowerCandidates.length})+"\n");
}
console.log(JSON.stringify({ceiling,after,checked,bestSquarefreeUpperBound:best,validated,primePowerCandidates,finiteMatches},null,2));
