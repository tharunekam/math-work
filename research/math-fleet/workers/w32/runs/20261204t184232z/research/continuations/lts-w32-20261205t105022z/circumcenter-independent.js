// Independent BigInt circumcenter construction and palette-union closure.
// Run beside circumcenter-search.js and circumcenter-results.json with Node.
const fs=require("fs");
const src=fs.readFileSync(__dirname+"/circumcenter-search.js","utf8");
const scopes=JSON.parse(src.slice(src.indexOf("const scopes=")+13,src.indexOf(";\nfunction experiment")));
const results=JSON.parse(fs.readFileSync(__dirname+"/circumcenter-results.json","utf8"));
function independent(scopes,results){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
 const norm=(x,y)=>x*x+y*y;
 const rational=(a,b)=>{let g=gcd(a,b);return `${a/g}/${b/g}`};
 function circum(P,Q,R){
  const [x,y]=P,[u,v]=[Q[0]-x,Q[1]-y],[w,z]=[R[0]-x,R[1]-y];
  let d=2n*(u*z-v*w);if(d===0n)return null;
  let a=x*d+norm(u,v)*z-v*norm(w,z),c=y*d+u*norm(w,z)-norm(u,v)*w;
  if(d<0n){a=-a;c=-c;d=-d}
  let g=gcd(gcd(a,c),d);return [a/g,c/g,d/g]
 }
 function verifyScope(scope,original){
 const A=scope.A.map(P=>P.map(BigInt));let centers=new Map(),tri=0;
 for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let l=j+1;l<A.length;l++){
 const C=circum(A[i],A[j],A[l]);if(C){tri++;centers.set(C.join(","),C)}
 }
 let hist={},pals=new Map(),max=Math.max(...scope.ks);
 for(let [a,c,d] of centers.values()){
 let S=new Set(A.map(([x,y])=>rational(norm(x*d-a,y*d-c),d*d)));
 if(S.has("0/1"))continue;hist[S.size]=(hist[S.size]||0)+1;
 if(S.size>max)continue;
 let key=[...S].sort().join(";");if(!pals.has(key))pals.set(key,{S,count:0});pals.get(key).count++;
 }
 if(tri!==original.noncollinearTriples||centers.size!==original.distinctCenters||JSON.stringify(hist)!==JSON.stringify(original.pinnedPaletteHistogram))throw Error("geometry mismatch "+scope.name);
 let tests=scope.ks.map((k,i)=>{
  const G=[...pals.values()].filter(g=>g.S.size<=k),seen=new Set();
  function dfs(U){
    let key=[...U].sort().join(";");if(seen.has(key))return false;seen.add(key);
    let reached=0,possible=0,children=[];
    for(let g of G){
      let V=new Set([...U,...g.S]);if(V.size>k)continue;possible+=g.count;
      if(V.size===U.size)reached+=g.count;else children.push(V);
    }
    if(reached>=A.length)return true;if(possible<A.length)return false;
    for(let V of children)if(dfs(V))return true;return false;
  }
  let count=G.reduce((s,g)=>s+g.count,0),answer=dfs(new Set());
  let expected=original.tests[i];
  if(answer!==expected.exists||count!==expected.candidatePins||G.length!==expected.groups)throw Error("decision mismatch "+scope.name+" "+k);
  if(answer){
    const H={};for(let t of expected.witness.pins){let [a,c,d]=t.map(BigInt);for(let [x,y] of A){let key=rational(norm(x*d-a,y*d-c),d*d);H[key]=(H[key]||0)+1}}
    if(Object.keys(H).length!==Object.keys(expected.witness.histogram).length||Object.keys(H).some(key=>H[key]!==expected.witness.histogram[key]))throw Error("witness mismatch");
  }
  return {k,answer,candidatePins:count,groups:G.length,unionsVisited:seen.size};
 });
 return {name:scope.name,noncollinearTriples:tri,distinctCenters:centers.size,tests};
 }
 return scopes.map((s,i)=>verifyScope(s,results[i]));
}
console.log(JSON.stringify(independent(scopes,results),null,2));
