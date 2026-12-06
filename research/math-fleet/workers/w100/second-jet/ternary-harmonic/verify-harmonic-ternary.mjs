// Exact first-jet certificate for a trace-free ternary cubic in a maximal frame.
// Run with Node.js 20 or later. Only integer identities are used in the final verification.
import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";

function compositions(degree, variables) {
  if (variables === 1) return [[degree]];
  const result = [];
  for (let head = degree; head >= 0; --head)
    for (const tail of compositions(degree-head, variables-1)) result.push([head,...tail]);
  return result;
}
const triples = [];
for (let i=0;i<3;i++) for (let j=i;j<3;j++) for (let k=j;k<3;k++) triples.push([i,j,k]);
function tensor(coefficients) {
  return Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>
    Array.from({length:3},(_,k)=>coefficients[triples.findIndex(t=>t.join() === [i,j,k].sort().join())])));
}
function normal(c,a,u,v) { return tensor([u,v,a,-u,0,0,-v,-c-a,0,c]); }
function coefficientMatrices(forms=[normal(1,0,0,0),normal(0,1,0,0),normal(0,0,1,0),normal(0,0,0,1)], fullJet=false) {
  const monomials=[];
  for(let x=0;x<=4;x++) for(let y=0;y<=4-x;y++) monomials.push([x,y,4-x-y]);
  const slot=(i,j,k,l)=>{
    const m=[0,0,0]; for(const q of [i,j,k,l]) ++m[q];
    return monomials.findIndex(x=>x.join()===m.join())*3;
  };
  const jets=[];
  for(const h of (fullJet ? [0,1,2,3,4,5,6,7,8,9] : [0,1,2,3,4,6,7])) {
    const v=Array(10).fill(0); v[h]=1;
    if(!fullJet){v[5]=-v[0]-v[3]; v[8]=-v[1]-v[6]; v[9]=-v[2]-v[7];}
    jets.push(tensor(v));
  }
  const matrices=[];
  for(const C of forms) {
    const columns=[];
    for(let r=0;r<3;r++) for(const B of jets) {
      const column=Array(45).fill(0);
      for(let i=0;i<3;i++) for(let j=0;j<3;j++) for(let b=0;b<3;b++)
        for(let k=0;k<3;k++) for(let l=0;l<3;l++){
          column[slot(r,j,k,l)+i] += 2*C[i][j][b]*B[b][k][l]-4*B[i][j][b]*C[b][k][l];
          column[slot(j,b,k,l)+i] += 5*C[r][j][b]*B[i][k][l];
        }
      columns.push(column);
    }
    matrices.push(columns);
  }
  function gcd(a,b){return b?gcd(b,a%b):Math.abs(a);}
  for(let s=0;s<45;s++) {
    const factor=matrices.reduce((g,B)=>B.reduce((g,c)=>gcd(g,c[s]),g),0);
    if(factor>1) for(const B of matrices) for(const col of B) col[s]/=factor;
  }
  return matrices;
}
function homogeneousRows(base,degree=4,targetMonomials=null) {
  const mon=compositions(degree,base.length), previous=compositions(degree-1,base.length);
  const index=new Map(mon.map((m,i)=>[m.join(),i]));
  const rows=[];
  for(const degree3 of previous) {
    const slots=base.map((_,k)=>{const m=degree3.slice();++m[k];return 21*index.get(m.join());});
    for(let i=0;i<45;i++){
      const row=[];
      for(let k=0;k<base.length;k++) for(let j=0;j<21;j++)
        if(base[k][j][i]) row.push([slots[k]+j,base[k][j][i]]);
      rows.push(row);
    }
  }
  const goals=[];
  const polys=targetMonomials??[[[3,0,1,0]],[[3,0,0,1]],[[2,2,0,0],[3,1,0,0]]];
  for(const terms of polys) for(let j=0;j<21;j++) {
    goals.push(terms.map(m=>21*index.get(m.join())+j));
  }
  return {N:21*mon.length,rows,goals,degree};
}
function selectRows(rows,N) {
  const p=1009, inv=Array(p).fill(0), known=[], pivots=[];
  inv[1]=1; for(let i=2;i<p;i++) inv[i]=p-Math.floor(p/i)*inv[p%i]%p;
  for(let id=0;id<rows.length;id++) {
    const r=new Int32Array(N);
    for(const [i,v] of rows[id]) r[i]=(v%p+p)%p;
    for(let i=0;i<N;i++) {
      if(!r[i]) continue;
      if(!known[i]) {
        const c=inv[r[i]];
        for(let j=i;j<N;j++) r[j]=r[j]*c%p;
        known[i]=r; pivots.push([i,id]); break;
      }
      const c=p-r[i], u=known[i];
      for(let j=i;j<N;j++) r[j]=(r[j]+c*u[j])%p;
    }
  }
  return pivots;
}
function connectedBlocks(rows,pivots) {
  const lookup=new Map(pivots.map(([c],i)=>[c,i]));
  const neighbors=rows.map(row=>row.flatMap(([c])=>lookup.has(c)?[lookup.get(c)]:[]));
  const reverse=Array.from({length:rows.length},()=>[]);
  neighbors.forEach((row,i)=>row.forEach(j=>reverse[j].push(i)));
  const seen=new Set(),blocks=[];
  for(let start=0;start<rows.length;start++) {
    if(seen.has(start)) continue;
    const chosen=[],cs=new Set(),q=[start];seen.add(start);
    while(q.length) {
      const i=q.pop();chosen.push(i);
      for(const j of neighbors[i]) if(!cs.has(j)) {
        cs.add(j);
        for(const l of reverse[j]) if(!seen.has(l)){seen.add(l);q.push(l);}
      }
    }
    const cols=[...cs].sort((a,b)=>a-b); chosen.sort((a,b)=>a-b);
    assert.equal(chosen.length,cols.length); blocks.push({chosen,cols});
  }
  return blocks;
}
function gcdBig(a,b){return b?gcdBig(b,a%b):(a<0n?-a:a);}
function exactDivision(a,b){assert(b!==0n&&a%b===0n);return a/b;}
function verify(data) {
  const {N,rows:all,goals}=data,pivots=selectRows(all,N);
  const rows=pivots.map(([,i])=>all[i]);
  const blocks=connectedBlocks(rows,pivots);
  const weights=data.coefficients??goals.map(g=>g.map(()=>1));
  const solutions=goals.map(()=>({v:new Map(),den:1n})),determinants=[];
  for(const {chosen,cols} of blocks) {
    const n=chosen.length, ix=new Map(cols.map((col,i)=>[pivots[col][0],i]));
    const indices=goals.flatMap((g,i)=>g.some(j=>ix.has(j))?[i]:[]);
    const width=n+indices.length,M=Array.from({length:n},()=>Array(width).fill(0n));
    for(let j=0;j<n;j++) for(const [c,w] of rows[chosen[j]])if(ix.has(c))M[ix.get(c)][j]=BigInt(w);
    for(let j=0;j<indices.length;j++)goals[indices[j]].forEach((c,k)=>{
      if(ix.has(c))M[ix.get(c)][n+j]+=BigInt(weights[indices[j]][k]);
    });
    let previous=1n;
    for(let k=0;k<n-1;k++) {
      let s=k;while(s<n&&!M[s][k])++s;assert(s<n);[M[k],M[s]]=[M[s],M[k]];
      const a=M[k],pivot=a[k];
      for(let i=k+1;i<n;i++) {
        const b=M[i],v=b[k];
        for(let j=k+1;j<width;j++) if(b[j]||v&&a[j]) b[j]=exactDivision(pivot*b[j]-v*a[j],previous);
        b[k]=0n;
      }previous=pivot;
    }
    const det=M[n-1][n-1];assert(det!==0n);determinants.push(det.toString());
    for(let j=0;j<indices.length;j++) {
      const sol=Array(n).fill(0n);
      for(let i=n-1;i>=0;i--) {
        let b=M[i][n+j]*det;for(let k=i+1;k<n;k++)b-=M[i][k]*sol[k];
        sol[i]=exactDivision(b,M[i][i]);
      }
      let g=sol.reduce(gcdBig,det);if(det<0n)g=-g;
      const d=det/g,old=solutions[indices[j]],den=old.den*d/gcdBig(old.den,d);
      if(den!==old.den)for(const [k,v] of old.v)old.v.set(k,v*(den/old.den));
      for(let k=0;k<n;k++)if(sol[k])old.v.set(chosen[k],sol[k]/g*(den/d));
      old.den=den;
    }
  }
  for(let h=0;h<goals.length;h++) {
    const {v,den}=solutions[h],full=Array(N).fill(0n);
    for(const [i,coef] of v)for(const [c,w] of rows[i])full[c]+=coef*BigInt(w);
    goals[h].forEach((c,k)=>{full[c]-=den*BigInt(weights[h][k]);});
    assert(full.every(x=>x===0n));assert(den>0n);
  }
  return {linear_equations:45,jet_coordinates:21,degree:data.degree,coordinates:N,selected_rows:rows.length,
    blocks:blocks.map(b=>b.chosen.length),determinants,verified_integer_identities:goals.length};
}
function binaryKernel(base,a) {
  const p=1009, inv=Array(p).fill(0), R=[];
  inv[1]=1;for(let i=2;i<p;i++)inv[i]=p-Math.floor(p/i)*inv[p%i]%p;
  const original=Array.from({length:45},(_,i)=>Array.from({length:21},(_,j)=>base[0][j][i]+a*base[1][j][i]));
  for(const v of original)R.push(v.map(x=>(x%p+p)%p));
  const pivot=[];let n=0;
  for(let j=0;j<21;j++){
    let k=n;while(k<45&&!R[k][j])k++;if(k===45)continue;[R[n],R[k]]=[R[k],R[n]];
    const t=inv[R[n][j]];for(let c=j;c<21;c++)R[n][c]=R[n][c]*t%p;
    for(let i=0;i<45;i++)if(i!==n&&R[i][j]){const d=p-R[i][j];for(let c=j;c<21;c++)R[i][c]=(R[i][c]+d*R[n][c])%p;}
    pivot.push(j);n++;
  }
  assert.equal(n,20);const free=Array.from({length:21},(_,i)=>i).find(i=>!pivot.includes(i));
  const v=Array(21).fill(0);v[free]=1;for(let i=0;i<n;i++)v[pivot[i]]=(p-R[i][free])%p;
  for(let d=1;d<=30;d++){
    const x=v.map(t=>{const w=t*d%p;return w>p/2?w-p:w;});
    if(original.every(r=>r.reduce((s,t,j)=>s+t*x[j],0)===0)) {
      let g=0n;for(const z of x)g=gcdBig(g,BigInt(z));
      return {a,rank:n,witness:x.map(t=>Number(BigInt(t)/g))};
    }
  }throw Error("An integer kernel witness was expected.");
}
export {tensor,coefficientMatrices,homogeneousRows,verify};
if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url){
  const base=coefficientMatrices();
  const result=verify(homogeneousRows(base));
  result.binary_kernels=[binaryKernel(base,0),binaryKernel(base,-1)];
  console.log(JSON.stringify(result,null,2));
}
