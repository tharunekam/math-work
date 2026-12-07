import assert from 'node:assert/strict'
// Block tables from Vedran Krcadinac's S(2,3,13) catalogue, shifted to 0..12.
const designs=[[[0,1,2],[0,3,4],[0,5,6],[0,7,8],[0,9,10],[0,11,12],[1,3,5],[1,4,7],[1,6,8],[1,9,11],[1,10,12],[2,3,9],[2,4,5],[2,6,10],[2,7,11],[2,8,12],[3,6,11],[3,7,12],[3,8,10],[4,6,12],[4,8,9],[4,10,11],[5,7,10],[5,8,11],[5,9,12],[6,7,9]],[[0,1,2],[0,3,4],[0,5,6],[0,7,8],[0,9,10],[0,11,12],[1,3,5],[1,4,7],[1,6,8],[1,9,11],[1,10,12],[2,3,9],[2,4,5],[2,6,10],[2,7,12],[2,8,11],[3,6,11],[3,7,10],[3,8,12],[4,6,12],[4,8,9],[4,10,11],[5,7,11],[5,8,10],[5,9,12],[6,7,9]]]
function determinant(M){
  const a=M.map(row=>row.map(x=>BigInt(x)));let sign=1n,divisor=1n;
  for(let i=0;i<a.length-1;i++){
    let k=i;while(k<a.length&&a[k][i]===0n)k++;
    if(k===a.length)return 0n;
    if(k!==i){const t=a[k];a[k]=a[i];a[i]=t;sign=-sign;}
    for(let r=i+1;r<a.length;r++)for(let s=i+1;s<a.length;s++){
      const numerator=a[r][s]*a[i][i]-a[r][i]*a[i][s];
      assert.equal(numerator%divisor,0n);
      a[r][s]=numerator/divisor;
    }
    divisor=a[i][i];
  }
  return sign*a.at(-1).at(-1);
}
for(const [index,B] of designs.entries()){
  const hist={};let singular=0;
  for(const line of B){
    const points=Array.from({length:13},(_,i)=>i).filter(x=>!line.includes(x));
    const lines=B.filter(r=>r.every(x=>!line.includes(x)));
    assert.equal(points.length,10);assert.equal(lines.length,10);
    const M=points.map(x=>lines.map(r=>+r.includes(x)));
    const det=determinant(M),abs=String(det<0n?-det:det);
    hist[abs]=(hist[abs]??0)+1;
    if(det===0n){
      singular++;
      let witness;
      for(let j=0;j<10&&!witness;j++){
        const v=M[0].map((_,k)=>((j+k)%2===0?1n:-1n)*determinant(M.filter((_,i)=>i!==j).map(r=>r.filter((_,s)=>s!==k))));
        if(!v.every(x=>x===0n))witness=v;
      }
      assert.ok(witness);
      const mag=witness.find(x=>x>0n);assert.ok(mag);
      assert.equal(witness.filter(x=>x===mag).length,3);
      assert.equal(witness.filter(x=>x===-mag).length,3);
      assert.equal(witness.filter(x=>x===0n).length,4);
      for(const row of M)assert.equal(row.reduce((s,n,i)=>s+BigInt(n)*witness[i],0n),0n);
    }
  }
  assert.deepEqual(hist,index===0?{'12':13,'21':13}:{'0':4,'12':1,'15':3,'21':6,'24':9,'33':3});
  assert.equal(singular,index===0?0:4);
  console.log(index,hist);
}
