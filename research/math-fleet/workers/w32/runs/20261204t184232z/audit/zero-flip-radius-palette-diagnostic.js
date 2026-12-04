"use strict";
function testIndependentFlipRadii(){
  const multiply=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c;};
  const signature=(a,b)=>{const z=a.map((x,i)=>x+b[i]),m=z.length,c=Array(m).fill(0n);for(let h=0;h<m;h++)for(let j=0;j+h<m;j++)c[h]+=z[j]*z[j+h];return c.join(",");};
  const rows=[];
  for(const [r,s] of [[1,1],[2,1],[3,1],[4,1],[5,1],[6,1],[3,5],[4,6],[5,7],[6,8]]){
    const phase=[];for(let v=0;v<2**r;v++){let f=[1n];for(let j=0;j<r;j++){const a=BigInt(j+2);f=multiply(f,((v>>j)&1)?[a,1n]:[1n,a]);}phase.push(f);}
    const pts=[];let n=0,k=0n;
    for(let i=1;i<=s;i++){
      let h=(s===1)?[1n]:[BigInt(i),BigInt(2*s+1-2*i),BigInt(i)];let row=phase.map(z=>multiply(h,z));k=row[0].reduce((x,y)=>x+y,0n);pts.push(row);n+=row.length;
    }
    let flat=pts.flat(),all=new Set(),ref=new Set();
    for(let a=0;a<n;a++)for(let b=a;b<n;b++)all.add(signature(flat[a],flat[b]));
    for(const layer of pts)for(const a of layer)ref.add(signature(a,layer[0]));
    if(ref.size!==n||all.size<n)throw Error("phase/radius theorem mismatch");
    if(s===1&&all.size!==(3**r+1)/2)throw Error("single-cube count mismatch");
    rows.push({factors:r,radii:s,mass:k.toString(),pointsPerColor:n,actualReferencePairPalette:ref.size,completeCrossPalette:all.size});
  }
  return {status:"Exact integer-polynomial autocorrelation diagnostics, not Lean",model:"f_j=1+(j+2)X or reciprocal; radial multipliers i+(2s+1-2i)X+iX², 1<=i<=s (identity for s=1). Take trace degree >= maximum point degree+1. Count norms of every P+Q, never floating-point values.",rows};
}
console.log(JSON.stringify(testIndependentFlipRadii(),null,2));
