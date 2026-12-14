function finalActivity(records){
 const norm=(x,y)=>((2n*x-y)**2n+3n*y*y)/4n,dist=(a,b)=>norm(a[1]-b[1],a[2]-b[2]),gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,pop=m=>m.toString(2).replace(/0/g,"").length;
 const decode=L=>L.map(([t,x,y])=>[t,BigInt(x),BigInt(y)]),encode=L=>L.map(([t,x,y])=>[t,String(x),String(y)]);
 let out=[],edges=0;
 for(let x of records){
  const P=x.ps.map(BigInt),all=(1<<P.length)-1,prod=t=>P.reduce((s,p,i)=>t>>i&1?s*p:s,1n),mod=(a,p)=>(a%p+p)%p,roots=x.roots.map(BigInt),offset=x.offset.map(BigInt),tag=a=>P.reduce((s,p,i)=>mod(a[1]+roots[i]*a[2],p)===offset[i]?s|1<<i:s,0);
  function stats(A,B){
   let labels=new Set(),g=0n,R=0n,X=0n,act=0,core=all;
   for(let a of [...A,...B]){let v=norm(a[1],a[2]);if(v>R)R=v;if(tag(a)!==a[0]||pop(a[0])!==x.h)throw "tag";core&=a[0]}
   if(new Set([...A,...B].map(a=>a.slice(1).join(","))).size!==A.length+B.length||A.some(a=>B.some(b=>a[0]===b[0])))throw "disjoint";
   for(let a of A)for(let b of B){let v=dist(a,b);if(v<=0n||v%prod(a[0]&b[0]))throw "coverage";labels.add(v);if(v>X)X=v;g=gcd(g,v);P.forEach((p,i)=>{if(v%p===0n)act|=1<<i})}
   return {n:A.length,K:labels.size,gcd:String(g),R2:String(R),X:String(X),active:pop(act),activeMask:act,commonCore:core,subperiod:R<prod(all)**2n,A:encode(A),B:encode(B)};
  }
  for(let k of ["initial","final"]){let a=stats(decode(x[k].A),decode(x[k].B));for(let v of ["K","gcd","R2","X","active","subperiod"])if(a[v]!==x[k][v])throw "replay";edges+=a.n*a.n}
  let A=decode(x.final.A),B=decode(x.final.B),best=stats(A,B),checked=0,changed=false;
  if(best.active!==P.length){
   let sa=[...new Set(A.map(a=>a[0]))],sb=[...new Set(B.map(a=>a[0]))],winner=null;
   for(let t of sa)for(let s of sb){
    let U=A.filter(a=>a[0]!==t).concat(B.filter(a=>a[0]===s)),V=B.filter(a=>a[0]!==s).concat(A.filter(a=>a[0]===t));let z=stats(U,V);checked++;
    if(z.active===P.length&&z.gcd==="1"&&(!winner||z.K<winner.K))winner=z;
   }
   if(winner){best=winner;changed=true}
  }
  if(best.gcd!=="1"||best.active!==P.length||best.commonCore!==0)throw "unrepaired";
  out.push({...x,repaired:best,activitySwap:changed,activityTrials:checked});
 }
 return {replayedEdges:edges,records:out};
}
const fs=require('fs'); console.log(JSON.stringify(finalActivity(JSON.parse(fs.readFileSync(process.argv[2]))),null,2));
