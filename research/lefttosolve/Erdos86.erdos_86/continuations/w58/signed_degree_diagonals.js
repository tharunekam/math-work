'use strict';

// Exact tests for local signed degree, empty diagonals and the cubic bound.
function cube(n) {
  const N = 2 ** n;
  const edges = [], faces = [];
  const id = Array.from({length:N}, () => Array(n));
  for (let i=0; i<n; i++) for (let x=0; x<N; x++) {
    if (x & (1<<i)) continue;
    const y = x ^ (1<<i);
    id[x][i] = id[y][i] = edges.length;
    edges.push([x,y]);
  }
  for (let x=0; x<N; x++) for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) {
    if (x & ((1<<i)|(1<<j))) continue;
    const q=x^(1<<i), r=x^(1<<j), y=q^(1<<j);
    faces.push({vertices:[x,q,y,r], edges:[id[x][i],id[q][j],id[r][i],id[x][j]]});
  }
  const parity=Array(N).fill(0);
  for(let x=1;x<N;x++)parity[x]=(parity[x>>1]+(x&1))%2;
  return {n,N,edges,faces,parity};
}
function assert(ok,detail){ if(!ok) throw Error(detail); }
function gcd(a,b){ while(b){ const c=a%b; a=b; b=c; } return a; }
const counts={legal:0,harmonicShoreBounds:0,cubicBounds:0,markedEnergyIdentities:0,
  markedSquareBounds:0,degreeParityIdentities:0,constantMagnitudeNoTwo:0,constantMagnitudeWithEmpty:0,tailComparisons:0};
function inspect(c,mask) {
  const {N,n,edges,faces,parity}=c;
  const bit=edges.map((_,k)=>Number((mask>>BigInt(k))&1n));
  const totals=faces.map(f=>f.edges.reduce((s,k)=>s+bit[k],0));
  if(totals.includes(4))return false;
  counts.legal++;
  const d=Array(N).fill(0), b=Array(N).fill(0), h=Array(N).fill(0);
  for(const [k,[x,y]]of edges.entries())if(bit[k]){d[x]++;d[y]++;}
  for(const [k,f]of faces.entries()) {
    const array=totals[k]===0 ? b : totals[k]===2 ? h : null;
    if(array)for(const x of f.vertices)array[x]++;
  }
  const t=d.map(z=>2*z-n), E2=totals.filter(z=>z===2).length;
  const sum=a=>a.reduce((x,y)=>x+y,0), bsum=sum(b);
  if(E2===0 && t.every(v=>Math.abs(v)===Math.abs(t[0]))){
    assert(b.every(v=>n+2*v===t[0]**2),'constant folded degree forces constant empty count');
    counts.constantMagnitudeNoTwo++;
    if(bsum>0){
      assert(t.every(v=>v===-Math.abs(t[0])),'empty faces force low regular degree');
      assert(sum(t)<=-2*N,'constant folded degree with an empty square');
      counts.constantMagnitudeWithEmpty++;
    }
  }
  for(let x=0;x<N;x++){
    let neighborD=0;
    for(let i=0;i<n;i++)neighborD+=d[x^(1<<i)];
    assert((b[x]+h[x]+n*(n-1)/2+n*d[x]+neighborD)%2===0,'incident face parity');
    counts.degreeParityIdentities++;
  }
  const plus=BigInt(sum(t.map(z=>Math.max(0,z)))), scale=BigInt(N*N);
  const left=2n*scale*BigInt(sum(t.map((z,k)=>b[k]*Math.max(0,-z))));
  const right=plus**3n-BigInt(n)*scale*plus+4n*scale*BigInt(bsum)
      -16n*BigInt(n-1)*scale*BigInt(E2);
  assert(left>=right,'cubic negative-degree moment');counts.cubicBounds++;
  for(let a=1;a<n;a++)for(let l=0;l<a;l++){
    const high=t.filter(v=>v>=a), hs=sum(high);
    const low=sum(t.filter(v=>v<=-l).map(v=>n-v)), gap=a-l+4;
    const lower=(2*hs*hs-2*n*N*high.length-16*E2*N)*gap;
    const upper=Math.max(0,n-a-2)*N*low*gap+32*(n-2)*E2*N;
    assert(lower<=upper,'marked opposite degree tails');counts.tailComparisons++;
  }
  for(let shore=0;shore<=1;shore++){
    const side=t.map((_,x)=>x).filter(x=>parity[x]===shore);
    const den=side.map(x=>BigInt(n+2*(b[x]+h[x])));
    const mult=den.reduce((a,y)=>a/gcd(a,y)*y,1n);
    const val=side.reduce((v,x,k)=>v+BigInt(t[x]*t[x])*(mult/den[k]),0n);
    assert(val<=mult*BigInt(side.length),'shore harmonic bound');
    counts.harmonicShoreBounds++;
    const marks=[];
    if(n<=4)for(let m=0;m<2**side.length;m++)
      marks.push(side.filter((x,k)=>m&(1<<k)));
    else {
      marks.push([],side);
      for(let k=0;k<=n;k++)marks.push(side.filter(x=>d[x]<=k),side.filter(x=>d[x]>=k));
    }
    for(const marked of marks){
      const X=new Set(marked), image=Array(N).fill(0);
      for(const [k,[x,y]]of edges.entries()){
        if(X.has(x))image[y]+=2*bit[k]-1;
        if(X.has(y))image[x]+=2*bit[k]-1;
      }
      let empty=0,two=0,signedTwo=0;
      for(const [k,f]of faces.entries()){
        const [a,b1,c1,d1]=f.vertices;
        const ac=X.has(a)&&X.has(c1), bd=X.has(b1)&&X.has(d1);
        if(!ac&&!bd)continue;
        if(totals[k]===0)empty++;
        if(totals[k]===2){
          two++;
          const signs=f.edges.map(e=>2*bit[e]-1);
          signedTwo+=ac?signs[0]*signs[1]:signs[0]*signs[3];
        }
      }
      const norm=sum(image.map(v=>v*v));
      assert(norm===n*X.size+4*(empty+signedTwo),'marked squared adjacency');
      counts.markedEnergyIdentities++;
      const signedSum=sum(marked.map(x=>t[x]));
      assert(2*signedSum**2<=N*(n*X.size+4*(empty+two)),'marked square bound');
      counts.markedSquareBounds++;
    }
  }
  return true;
}
const all={};
for(const n of [2,3]){
  const c=cube(n);let total=0;
  for(let m=0;m<2**c.edges.length;m++)total+=Number(inspect(c,BigInt(m)));
  all['Q'+n]=total;
}
const examples=[[4,'c3000081'],[4,'e7dbe77e'],[5,'8b03401301c128008d92'],
  [6,'9737c86897c837689737c868677c7cccabbabaaa011c1ccc']];
for(const [n,hex]of examples)assert(inspect(cube(n),BigInt('0x'+hex)),'example is square-free');
process.stdout.write(JSON.stringify({scope:'exact integer checks of finite inequalities; no root verification',
  allSquareFree:all,examples,counts},null,2)+'\n');
