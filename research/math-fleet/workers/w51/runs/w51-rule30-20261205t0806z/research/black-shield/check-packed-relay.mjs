import assert from 'node:assert/strict';

function family(width, low, prefix, ticks, expected, target, finalTarget) {
  const lanes=2**width, full=(1n<<BigInt(lanes))-1n;
  const all=[];
  for(let j=0;j<low+width;j++) {
    if(j<low) all.push((prefix>>j)&1 ? full : 0n);
    else {
      const stride=2**(j-low), ones=(1n<<BigInt(stride))-1n;
      let value=0n;
      for(let i=stride;i<lanes;i+=2*stride)value|=ones<<BigInt(i);
      all.push(value);
    }
  }
  let current=all;
  for(let t=0;t<ticks;t++)
    current=current.map((p,j)=>p^((current[j+1]??0n)|(current[j+2]??0n)));
  let matched=full;
  for(let j=0;j<4;j++)matched&=((expected>>j)&1) ? current[j] : (full^current[j]);
  const bad=matched & (finalTarget ? current[target] : (full^all[target]));
  assert.equal(bad,0n);
  let matches=0;
  for(let i=0;i<lanes;i++) {
    const word=prefix+2**low*i;
    let y=word;
    for(let t=0;t<ticks;t++)y^=(y>>>1)|(y>>>2);
    const agree=(y&15)===expected;
    assert.equal(Number((matched>>BigInt(i))&1n),Number(agree));
    if(agree) {
      matches++;
      assert.equal(((finalTarget?y:word)>>target)&1,finalTarget?0:1);
    }
  }
  return {prefix,lanes,matches};
}
const white=Array.from({length:8},(_,i)=>family(13,11,359+16*(i%2)+512*Math.floor(i/2),9,8,5,true));
const black=Array.from({length:4},(_,i)=>family(10,10,520+4*(i%2)+32*Math.floor(i/2),8,10,11,false));
console.log(JSON.stringify({white,black}));
