import assert from 'node:assert/strict';

const step=(n,wall)=>(n>>1n)^(n|((n<<1n)|BigInt(wall)));
function ord(n) {
  if(n<0n)n=-n;
  assert.notEqual(n,0n);
  let h=0;
  while(n%2n===0n){n/=2n;h++;}
  return h;
}

let rows=0,comparisons=0,ticks=0,spectra=0,largestGap=0;
for(let r=1;r<=8;r++){
  const d=r-1;
  const base=BigInt(((d%2===0?5:1)*2**d-2)/3);
  for(const q of [...Array(4096).keys(),2**25-1,2**26+5,2**30-1]){
    let n=base+(BigInt(q)<<BigInt(r));
    for(let i=0;i<r;i++)n=step(n,1);
    const h=ord(n);let m=n;
    for(let i=0;i<h;i++)m=step(m,0);
    const g=ord(3n*m+1n);
    assert.ok(g>0);
    assert.equal(g,ord(3n*(n>>BigInt(h))+((-1n)**BigInt(h))));
    let z=n,word=[];
    for(let t=0;t<=h+g;t++){word.push(Number(z&1n));z=step(z,0);ticks++;}
    for(let t=0;t<word.length;t++)assert.equal(word[t],Number(h<=t && t<h+g));
    const actual=new Set();
    for(let j=0;j<Math.max(34,h+2);j++){
      const k=(h===j?h+g:Math.min(h,j));
      assert.equal(word.findIndex((b,t)=>b!==Number(j<=t)),k);
      assert.equal(ord(3n*n+((-2n)**BigInt(j))),k);
      actual.add(k);comparisons++;
    }
    if(r<=3){
      assert.deepEqual([...actual].sort((a,b)=>a-b),[...Array(h+1).keys(),h+g]);
      spectra++;
    }
    largestGap=Math.max(largestGap,g);
    rows++;
  }
}
console.log(JSON.stringify({rows,comparisons,ticks,spectra,largestGap},null,2));
