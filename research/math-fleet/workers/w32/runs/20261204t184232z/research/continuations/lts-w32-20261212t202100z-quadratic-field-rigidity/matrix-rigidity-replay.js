function rigidityReplay(){
 const Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}let a=n<0n?-n:n,b=d;while(b){[a,b]=[b,a%b]}return [n/a,d/a]};
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],str=a=>`${a[0]}/${a[1]}`;
 const dot=(a,b)=>a.reduce((s,v,i)=>add(s,mul(v,b[i])),Q(0));
 function solve(A,b){
  let m=A.map((r,i)=>[...r,b[i]]),n=A[0].length,rank=0;
  for(let k=0;k<n;k++){
   let i=m.findIndex((r,j)=>j>=rank&&r[k][0]!==0n);if(i<0)throw Error("rank deficient");[m[i],m[rank]]=[m[rank],m[i]];
   let p=m[rank][k];m[rank]=m[rank].map(x=>div(x,p));
   for(let j=0;j<m.length;j++)if(j!==rank){let q=m[j][k];m[j]=m[j].map((x,l)=>sub(x,mul(q,m[rank][l])))}
   rank++;
  }
  for(let i=n;i<m.length;i++)if(m[i][n][0])throw Error("inconsistent");
  return m.slice(0,n).map(r=>r[n])
 }
 function recover(D){
  const cross=(i,j)=>div(sub(add(D[i][0],D[0][j]),add(D[i][j],D[0][0])),Q(2));
  let M=[[cross(1,1),cross(1,2)],[cross(2,1),cross(2,2)]],Mt=[[M[0][0],M[1][0]],[M[0][1],M[1][1]]];
  let X=D.map((_,i)=>solve(Mt,[cross(i,1),cross(i,2)]));
  let Y=D[0].map((_,j)=>solve(M,[cross(1,j),cross(2,j)]));
  let mono=([x,y])=>[mul(x,x),mul(Q(2),mul(x,y)),mul(y,y),mul(Q(2),x),mul(Q(2),y)];
  let [g11,g12,g22,h1,h2]=solve(X.map(mono),D.map(r=>sub(r[0],D[0][0])));
  let G=[[g11,g12],[g12,g22]],h=[h1,h2],t=solve(G,h);
  let V=Y.map(y=>solve(G,M.map(r=>dot(r,y))));
  let norm=x=>dot(x,G.map(r=>dot(r,x))),predicted=norm(t),bad=0,checked=0;
  for(let i=0;i<X.length;i++)for(let j=0;j<V.length;j++){
   const diff=X[i].map((x,l)=>sub(add(t[l],x),V[j][l]));
   if(!eq(norm(diff),D[i][j]))bad++;checked++;
  }
  return {G:G.map(r=>r.map(str)),t:t.map(str),det:str(sub(mul(g11,g22),mul(g12,g12))),predicted:str(predicted),base:str(D[0][0]),bad,checked}
 }
 let rows=[];
 for(let d of [1,3,5,65,377,1105,1885,1313,9265,4390165]){
  // Non-axis-aligned independent anchors and affine masks in the input metric.
  let A=[[0,0],[2,1],[1,3],[-2,-1],[-1,-3],[3,4],[4,-1],[0,5],[5,0]];
  let B=[[1,1],[4,2],[2,5],[0,3],[-2,4],[5,-2],[-1,-1],[3,0],[7,1]];
  let D=A.map(([x,y])=>B.map(([u,v])=>Q((x-u)**2+d*(y-v)**2)));
  let r=recover(D),shift=recover(D.map(row=>row.map(z=>add(z,Q(7,3))))),scale=recover(D.map(row=>row.map(z=>mul(z,Q(5,7)))));
  if(r.bad!==0||scale.bad!==0||shift.bad!==shift.checked||shift.predicted!==r.predicted||JSON.stringify(shift.G)!==JSON.stringify(r.G)||r.det!==`${25*d}/1`)throw Error("rigidity reconstruction");
  rows.push({d,original:r,shifted:shift,scaled:scale});
 }
 return {kind:"exact rational matrix reconstruction; same-worker algebra stress test; not an asymptotic construction",rows,completeEntries:rows.reduce((s,r)=>s+r.original.checked+r.shifted.checked+r.scaled.checked,0)};
}
console.log(JSON.stringify(rigidityReplay(),null,2));
