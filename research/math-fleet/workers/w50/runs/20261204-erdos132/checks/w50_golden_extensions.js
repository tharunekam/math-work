// Exact independently implemented golden-metric extension census. Node.js; no dependencies.
function census(){
 const z=[0n,0n], one=[1n,0n], add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]+3n*a[1]*b[1]], sc=(a,k)=>[a[0]*k,a[1]*k], sq=a=>mul(a,a), eq=(a,b)=>a[0]===b[0]&&a[1]===b[1], key=a=>a.join(",");
 const assert=(c,m)=>{if(!c)throw Error(m)};
 function fadd(a,b){let r=0,p=1;for(let k=0;k<4;k++,p*=3){r+=((Math.floor(a/p)+Math.floor(b/p))%3)*p}return r}
 function fneg(a){return fadd(a,a)}
 function shift(a){let h=Math.floor(a/27);return fadd((a%27)*3,h+3*((3-h)%3))}
 function fmul(a,b){let r=0;while(b){let digit=b%3;for(let i=0;i<digit;i++)r=fadd(r,a);b=Math.floor(b/3);a=shift(a)}return r}
 function norm(a){let b=1;for(let i=0;i<10;i++)b=fmul(b,a);return b}
 const labs=[1,2,43,44,75,76,77];
 const cases=[
 ["A",[0,1,3,5,10,23,27,29,34,43,57],[[1,0],[-1,3],[1,2],[-1,5],[0,1],[1,1],[-1,4]]],
 ["B",[0,1,3,11,14,35,39,43,56,65,71],[[1,0],[8,-3],[4,-1],[11,-4],[15,-5],[1,1],[29,-11]]]];
 let out=[];
 for(let [name,pts,values] of cases){
 const P=values.map(a=>a.map(BigInt)),n=pts.length;
 const d=pts.map((a,i)=>pts.map((b,j)=>i===j?z:P[labs.indexOf(norm(fadd(a,fneg(b))))]));
 const g=(i,j)=>sub(add(d[0][i],d[0][j]),d[i][j]);
 const D=sub(mul(g(1,1),g(2,2)),sq(g(1,2)));
 assert(eq(g(1,1),[2n,0n]),"first anchor");
 const X=pts.map((_,i)=>g(1,i)),Y=pts.map((_,i)=>sub(sc(g(2,i),2n),mul(g(1,2),X[i])));
 const Q=(x,y)=>add(mul(D,sq(x)),sq(y)), fourD=sc(D,4n);
 // Verify chart against every original metric entry.
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)assert(eq(Q(sub(X[i],X[j]),sub(Y[i],Y[j])),mul(fourD,d[i][j])),"chart");
 const F=X.map((x,i)=>Q(x,Y[i]));
 let L=0,C=0,triples=0,assignments=0,passed=0,survivors=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
 let dx=sub(X[j],X[i]),dy=sub(Y[j],Y[i]),c=0;
 for(let h=0;h<n;h++)if(eq(mul(dx,sub(Y[h],Y[i])),mul(dy,sub(X[h],X[i]))))c++;
 L=Math.max(L,c);
 for(let k=j+1;k<n;k++){
  let a=sc(mul(D,dx),2n), b=sc(dy,2n), c=sc(mul(D,sub(X[k],X[i])),2n), e=sc(sub(Y[k],Y[i]),2n);
  let E=sub(mul(a,e),mul(b,c));if(eq(E,z))continue;triples++;
  let den=mul(fourD,sq(E)), old=new Set(P.map(p=>key(mul(den,p))));
  const solve=(r,s,t)=>{
    let R=sub(sub(F[j],F[i]),mul(fourD,sub(s,r))), S=sub(sub(F[k],F[i]),mul(fourD,sub(t,r)));
    return [sub(mul(R,e),mul(b,S)),sub(mul(a,S),mul(c,R))];
  };
  const dist=(u,v,h)=>Q(sub(u,mul(E,X[h])),sub(v,mul(E,Y[h])));
  let [u,v]=solve(z,z,z),radius=dist(u,v,i); C=Math.max(C,pts.filter((_,h)=>eq(dist(u,v,h),radius)).length);
  for(const r of P)for(const s of P)for(const t of P){
   assignments++;let [u,v]=solve(r,s,t);
   if(!eq(dist(u,v,i),mul(den,r)))continue;
   assert(eq(dist(u,v,j),mul(den,s))&&eq(dist(u,v,k),mul(den,t)),"three distances");
   passed++;let ds=pts.map((_,h)=>dist(u,v,h));
   if(ds.some(x=>eq(x,z)))continue;
   const fresh=new Set(ds.map(key).filter(x=>!old.has(x)));
   if(fresh.size<=1)survivors++;
  }
 }
 }
 assert(L+C<n,"noncollinear triple completeness");assert(survivors===0,"extension exists");
 out.push({case:name,max_line:L,max_circle:C,noncollinear_triples:triples,assignments,first_distance_passed:passed,surviving_assignments:survivors});
 }
 return out;
}
console.log(JSON.stringify(census(),null,2));
