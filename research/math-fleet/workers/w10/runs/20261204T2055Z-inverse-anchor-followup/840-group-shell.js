function runShell(source,radius,need=6){
 const L=new Function(source)();
 const abc=[1n,840n,305761n], C=abc.reduce((a,b)=>a*b,1n);
 const marks=[[0n,1n],[1n,22678n],[34n,3223675n],[363n,110991244n],[6347n,8104340628n]];
 const roots=abc.map(a=>-C/a),[r,s,v]=roots,F=[-r*s*v,r*s+s*v+v*r,-r-s-v,1n];
 const pts=marks.map(([x,y])=>[L.Q(C*x),L.Q(C*y)]);
 for(const [i,[x,y]] of marks.entries()){
   if(abc.reduce((f,a)=>f*(1n+a*x),1n)!==y*y||L.cmp(L.sq(pts[i][1]),L.V(F,pts[i][0]))!==0)
     throw Error("seed does not solve the model");}
 const ec={F,roots,pts};const pool=L.pointPool(ec,radius);
 const coordinates=pool.entries.map(p=>p.P[0]);
 const gen=L.cliqueNormalization(roots.map(L.Q),coordinates,need);
 return {abc:abc.map(String),marks:marks.map(p=>p.map(String)),model:{roots:roots.map(String),polynomial:F.map(String)},
 radius,need,sourceWords:pool.vectors,uniqueAbscissae:pool.entries.length,statistics:gen.stats,found:JSON.parse(L.j(gen.ys))};
}
module.exports=runShell;
