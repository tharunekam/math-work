import assert from 'node:assert/strict';

const west=[0,1,0,6,2,26], east=[0,63,36,45,40,43];
const bounds=[...Array(129).keys(),256,512,1024,4096];
let cases=0,updates=0,verifiedWhite=0,largestDistance=0;
const offsets={};
for(let r=1;r<=5;r++){
  offsets[r]=new Set();
  for(const N of bounds){
    const R=6*(N+r+2), shift=r+7, width=R+2*shift+1;
    let row=new Uint8Array(width);
    for(let x=-5;x<=R;x++)row[x+shift]=x<0?(west[r]>>(-x-1))&1:x===0?1:(east[r]>>((x-1)%6))&1;
    assert.equal(row[R+shift],1);
    for(let t=0;t<r;t++){
      assert.equal(row[shift],1);
      const next=new Uint8Array(width);
      for(let j=1;j+1<width;j++)next[j]=row[j-1]^(row[j]|row[j+1]);
      updates+=width-2;row=next;
    }
    assert.equal(row[shift],0);
    let first=1;while(!row[shift+first])first++;
    assert.ok(first>N);assert.ok(R+r>N);assert.equal(row[R+r+shift],1);
    for(let j=R+r+1;j+shift<row.length;j++)assert.equal(row[j+shift],0);
    offsets[r].add(first-R);largestDistance=Math.max(largestDistance,first);
    verifiedWhite+=first-1;cases++;
  }
}
console.log(JSON.stringify({cases,updates,verifiedWhite,largestDistance,
  firstDistancesRelativeToCut:Object.fromEntries(Object.entries(offsets).map(([r,s])=>[r,[...s]]))
},null,2));
