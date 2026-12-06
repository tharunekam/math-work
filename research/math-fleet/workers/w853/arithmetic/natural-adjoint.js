"use strict";
// Compute a full table of natural-distance first-deletion minors.
function allMinors(n) {
  if (!Number.isInteger(n)||n<1||n>10000) throw Error("invalid order");
  const base=n+2, encode=(r,a,b)=>(r*base+a)*base+b;
  const one=new Map([[0,1n]]);
  function step(current,pos,row,balance,rowsLeft,colsLeft) {
    const next=new Map(),newBalance=balance+(row?1:-1),x=BigInt(pos);
    function push(r,a,b,z){
      if(z===0n||r>colsLeft||r-newBalance>rowsLeft)return;
      const key=encode(r,a,b);next.set(key,(next.get(key)||0n)+z);
    }
    for(const [key,z] of current){
      if(z===0n)continue;
      const b=key%base,tmp=(key-b)/base,a=tmp%base,r=(tmp-a)/base,c=r-balance;
      if(row){
        // Open a new row slot or use one of the previously unmatched columns.
        push(r+1,a+1,b,z);push(r+1,a,b,-x*z);
        if(b)push(r,a,b-1,BigInt(b)*x*z);
        if(c>b)push(r,a,b,BigInt(c-b)*z);
      } else {
        push(r,a,b+1,z);push(r,a,b,-x*z);
        if(a)push(r-1,a-1,b,BigInt(a)*x*z);
        if(r>a)push(r-1,a,b,BigInt(r-a)*z);
      }
    }
    return next;
  }

  // Apply the transpose of a normal row or column transition.
  function backward(w,pos,row,balance,maxR,maxC) {
    const v=new Map(),x=BigInt(pos),get=(r,a,b)=>w.get(encode(r,a,b))||0n;
    for(let r=0;r<=maxR;r++) {
      const c=r-balance;
      if(c<0||c>maxC)continue;
      for(let a=0;a<=r;a++)for(let b=0;b<=c;b++) {
        let z;
        if(row) {
          z=get(r+1,a+1,b)-x*get(r+1,a,b);
          if(b)z+=BigInt(b)*x*get(r,a,b-1);
          if(c>b)z+=BigInt(c-b)*get(r,a,b);
        } else {
          z=get(r,a,b+1)-x*get(r,a,b);
          if(a)z+=BigInt(a)*x*get(r-1,a-1,b);
          if(r>a)z+=BigInt(r-a)*get(r-1,a,b);
        }
        if(z)v.set(encode(r,a,b),z);
      }
    }
    return v;
  }
  const suffix=Array(n+1);suffix[n]=one;
  for(let i=n-1;i>=0;i--) {
    const middle=backward(suffix[i+1],i,false,1,Math.min(i+1,n-i),Math.min(i,n-i-1));
    suffix[i]=backward(middle,i,true,0,Math.min(i,n-i),Math.min(i,n-i));
  }
  const C=Array.from({length:n},()=>Array(n).fill(0n));let prefix=one;
  for(let i=0;i<=Math.floor((n-1)/2);i++) {
    // Skip row i, then try each column omission through reversal symmetry.
    let gap=prefix;
    for(let j=i;j<n-i;j++) {
      if(j>i)gap=step(gap,j,true,-1,n-j-1,n-j);
      let cij=0n;
      for(const [k,z]of gap)cij+=z*(suffix[j+1].get(k)||0n);
      if(cij<0n)throw Error("negative minor");
      C[i][j]=C[j][i]=C[n-1-j][n-1-i]=C[n-1-i][n-1-j]=cij;
      if(j+1<n-i)gap=step(gap,j,false,0,n-j-1,n-j-1);
    }
    if(i+1<=Math.floor((n-1)/2)){
      prefix=step(prefix,i,true,0,n-i-1,n-i);
      prefix=step(prefix,i,false,1,n-i-1,n-i-1);
    }
  }
  const P=suffix[0].get(0)||0n;
  for(let i=0;i<n;i++) {
    let sum=0n;for(let j=0;j<n;j++)sum+=BigInt(Math.abs(i-j))*C[i][j];
    if(sum!==P)throw Error("Laplace row "+i+" at "+n);
  }
  return {P,C};
}
function bandCertificate(n) {
  const {P,C}=allMinors(n),B=Array(n).fill(0n),N=BigInt(n);
  for(let d=1;d<n;d++)for(let i=0;i+d<n;i++)B[d]+=2n*C[i][i+d];
  let min=null,where=[];
  for(let d=1;d+1<n;d++) {
    const gap=B[d]-B[d+1];
    if(min===null||gap<min){min=gap;where=[d];}else if(gap===min)where.push(d);
  }
  if(min===null||min<=0n||P<=0n)throw Error("missing strict band decrease at "+n);
  return {n,permanent:String(P),minimumDifference:String(min),attainingBands:where,scale:"1000000000",directionalSlopeLower:String((N*N*min*1000000000n)/(2n*P))};
}
module.exports={allMinors,bandCertificate};
if(require.main===module){
  const rows=[];for(let n=Number(process.argv[2]);n<=Number(process.argv[3]);n++)rows.push(bandCertificate(n));
  console.log(JSON.stringify(rows,null,2));
}
