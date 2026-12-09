// Exact finite-field regression for the glued-octahedra example.
// Run: node verify.mjs
let checks=0, cases=0, maxR=16;
const mod=(a,p)=>((a%p)+p)%p;
function rank(A,p){
  let r=0;
  for(let j=0;j<(A[0]?.length||0)&&r<A.length;j++){
    let i=r; while(i<A.length&&!A[i][j])i++;
    if(i===A.length)continue;
    [A[i],A[r]]=[A[r],A[i]];
    let inv=1; while(mod(inv*A[r][j],p)!==1)inv++;
    for(let k=j;k<A[r].length;k++)A[r][k]=mod(A[r][k]*inv,p);
    for(i=r+1;i<A.length;i++){
      let c=A[i][j];
      if(c)for(let k=j;k<A[i].length;k++)A[i][k]=mod(A[i][k]-c*A[r][k],p);
    }
    r++;
  }
  return r;
}
function assert(x){checks++;if(!x)throw Error("assertion failed");}
for(let r=1;r<=maxR;r++){
  let faces=[],edgeMap=new Map(),verts=new Set(),baseEdges=new Set(),baseVerts=new Set();
  for(let i=0;i<r;i++){
    let parts=[[0,1],[2+4*i,3+4*i],[4+4*i,5+4*i]];
    for(let a of parts[0])for(let b of parts[1])for(let c of parts[2]){
      let v=[a,b,c].sort((a,b)=>a-b),f=v.map(x=>i+":"+x);
      faces.push(f);
      for(let x of v)baseVerts.add(x);
      for(let x of f)verts.add(x);
      for(let j=0;j<3;j++)for(let k=j+1;k<3;k++){
        let e=f[j]+"|"+f[k];
        if(!edgeMap.has(e))edgeMap.set(e,edgeMap.size);
        baseEdges.add(v[j]+"|"+v[k]);
      }
    }
  }
  assert(baseVerts.size===4*r+2);
  assert(baseEdges.size===12*r);
  assert(verts.size===6*r);
  assert(edgeMap.size===12*r);
  assert(faces.length===8*r);
  let V=[...verts],
      A=Array.from({length:V.length},()=>Array(edgeMap.size).fill(0)),
      B=Array.from({length:edgeMap.size},()=>Array(faces.length).fill(0));
  for(let [e,j] of edgeMap){
    let [a,b]=e.split("|");
    A[V.indexOf(a)][j]=-1; A[V.indexOf(b)][j]=1;
  }
  for(let [j,f] of faces.entries()){
    B[edgeMap.get(f[1]+"|"+f[2])][j]=1;
    B[edgeMap.get(f[0]+"|"+f[2])][j]=-1;
    B[edgeMap.get(f[0]+"|"+f[1])][j]=1;
  }
  for(let p of [2,3,5,7]){
    let ar=rank(A.map(x=>x.map(y=>mod(y,p))),p),
        br=rank(B.map(x=>x.map(y=>mod(y,p))),p);
    assert(ar===5*r);
    assert(br===7*r);
    assert(faces.length-br===r);
    assert(faces.length-edgeMap.size+ar===r);
    assert(faces.length-edgeMap.size+baseVerts.size-1===1);
    cases++;
  }
}
console.log(JSON.stringify({cases,checks,maxR}));
