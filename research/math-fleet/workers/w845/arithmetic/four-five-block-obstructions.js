"use strict";

// node block-obstruction.js 4 [--direct]; change 4 to 5 for five-block rows.
// All inputs are generated exactly once before the optional all-ordinary
// comparison for h=1,L=4. No branch or time budget enters the certificate.
function solve(length, host, bound, direct) {
  const weights=[host, ...Array.from({length:9},(_,i)=>i+1).filter(k=>k!==host)];
  const offset=9*length+1;
  const products=weights.map(()=>new Int32Array(offset+bound+2));
  const params=weights.map(()=>new Int8Array(length+1));
  const bases=Array.from({length:bound+1},()=>new Int32Array(9));
  const newBits=Array.from({length:bound+1},(_,m)=>
    weights.map((k,i)=>i>0 && m%k===0 && m/k<=length));
  const pending=newBits.map(list=>list.flatMap((bit,i)=>bit ? [i] : []));
  const counts=Array(bound+1).fill(0);
  for (const p of products) p[offset]=1;

  function fixedSign(i,j) {
    const residue=j%length;
    return (residue===0 ? 1 : params[i][residue]) *
      (Math.floor(j/length)%2===0 ? 1 : params[i][length]);
  }
  function dfs(m) {
    ++counts[m-1];
    // Every polarity is fixed by degree 36. The known all-positive
    // polarity case for L=4, h=1 has already been reported publicly.
    if (length===4 && host===1 && m>36 &&
        params.slice(1).every(p=>p[length]===1)) return;
    if (m>bound) return;
    const d=offset+m;
    const deltas=bases[m];
    let total=0;
    for (let i=1;i<9;++i) {
      const k=weights[i], p=products[i-1];
      let a=0;
      if (direct) {
        for (let j=1;j*k<m;++j) a+=fixedSign(i,j)*p[d-j*k];
        if (m%k===0 && !newBits[m][i]) a+=fixedSign(i,m/k);
      } else {
        for (let j=1;j<length;++j) a+=params[i][j]*p[d-j*k];
        a+=params[i][length]*products[i][d-length*k];
      }
      deltas[i]=a;
      total+=a;
    }
    const rows=pending[m];
    for (let mask=0;mask<2**rows.length;++mask) {
      if (m===1 && host!==1 && mask!==0) continue;
      let sum=total;
      for (let t=0;t<rows.length;++t) {
        const i=rows[t], bit=(mask>>t)&1 ? -1 : 1;
        params[i][m/weights[i]]=bit;
        sum+=bit;
      }
      const limit=m%host===0 ? 1 : 0;
      for (let a=limit;a>=-limit;a-=2) {
        if ((m===1 && a<0) || Math.abs(a+sum)>1) continue;
        products[0][d]=a;
        for (let i=1;i<9;++i) {
          const add=newBits[m][i] ? params[i][m/weights[i]] : 0;
          products[i][d]=products[i-1][d]+deltas[i]+add;
        }
        dfs(m+1);
      }
    }
    for (const i of rows) params[i][m/weights[i]]=0;
  }
  dfs(1);
  return {host, length, firstEmptyDegree:counts.findIndex(n=>n===0),
    nodes:counts.reduce((a,b)=>a+b,0), counts};
}

const argumentsList=typeof process==="undefined" ? [] : process.argv.slice(2);
const length=Number(argumentsList[0]||4);
const direct=argumentsList.includes("--direct");
const observed=[];
const expected={
  4:[
    [69,3740054],[33,95974],[23,26752],[23,17328],
    [23,16645],[23,16645],[23,16645],[23,16645],[23,16645]],
  6:[[72,46256824],[33,369375],[26,95708],...Array.from({length:6},()=>[26,91705])],
  5:[
    [69,7642005],[39,146406],[23,32211],[23,27073],
    [23,27073],[23,27073],[23,27073],[23,27073],[23,27073]]};
if (!expected[length]) throw new Error("choose block length 4, 5 or 6");
for (let h=1;h<=9;++h) {
  const [degree,nodes]=expected[length][h-1];
  const r=solve(length,h,degree,direct);
  if (r.firstEmptyDegree!==degree || r.nodes!==nodes)
    throw new Error(JSON.stringify({h,expected:[degree,nodes],actual:r}));
  observed.push(r);
}
console.log(JSON.stringify(observed));
