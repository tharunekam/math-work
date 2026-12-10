// Exact Gaussian quotient check on both committed experiment sets.
function oriented(data){
 let stats={cases:0,coreEdges:0,orientedDivisorChecks:0,normalizedCoprimalityChecks:0,distinctOrientedDivisorTypes:0,allConstructionGroupsPresent:true};
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b,minus=(a,b)=>a.map((x,i)=>x-b[i]),abs=x=>x<0n?-x:x,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return abs(a)};
 const ck=(p,m)=>{if(!p)throw Error(m)};
 for(const row of data.results){
  let U=[[1n,0n]];for(let f of row.factors.map(x=>x.map(BigInt)))U=U.flatMap(z=>[mul(z,f),mul(z,conj(f))]);const T=BigInt(row.T),Q=BigInt(row.Q),q=1n+T*T,W=Q*q;
  const A=(h,x)=>mul(U[h],[q*x,q*q]),B=(g,y,sg)=>mul(U[g],[(q-2n)*y,q*q+BigInt(sg)*2n*T*y]);
  for(const name of ["scalarsB","controlScalarsB"]){let types=new Set();
   for(let h=0;h<U.length;h++)for(let x of row.scalarsA[h].map(BigInt))for(let g=0;g<U.length;g++)for(const [raw,sg] of row[name][g]){
    let d=minus(A(h,x),B(g,BigInt(raw),sg)),F=mul(U[h],[T,BigInt(sg)]);ck(norm(F)===W,"divisor norm");
    let z=mul(d,conj(F));ck(z.every(t=>t%W===0n),"Gaussian exact quotient integral");stats.orientedDivisorChecks++;
    let quotient=z.map(t=>t/W);ck(norm(d)===W*norm(quotient)&&gcd(norm(quotient),W)===1n,"exact norm factor");stats.normalizedCoprimalityChecks++;stats.coreEdges++;types.add(h+":"+sg);
   }
   if(name==="scalarsB"){ck(types.size===2*U.length,"all pin/target sign combinations");stats.distinctOrientedDivisorTypes+=types.size}
  }stats.cases++;
 }return stats;
}
const fs=require('fs');const data={results:['cross-angle-reflection.json','bundle-reflection.json'].flatMap(n=>JSON.parse(fs.readFileSync(__dirname+'/'+n,'utf8')).results)};console.log(JSON.stringify(oriented(data),null,2));
