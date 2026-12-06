import assert from 'node:assert/strict';

// The seven exceptions are the previously checked W51BlackPairDelay.worst table.
const exceptional=new Set([19,37,51,69,83,101,115]);
const v2=n=>{let k=0;if(n<0n)n=-n;assert.notEqual(n,0n);while((n&1n)===0n){k++;n>>=1n;}return k;};
const full=n=>(n<<1n)^(n|(n>>1n));
const forcing=(n,b)=>(n>>1n)^(n|((n<<1n)|BigInt(b)));
const offset=56n;
let cases=0,rareCases=0,steps=0,minimumDiffers=0,largest=0;
for(let q=0;q<256;q++){
  const n=256n*BigInt(q)+42n;
  let west=0n;
  for(let i=0n;i<32n;i++)if((n>>i)&1n)west|=1n<<(offset-i-1n);
  let atRelease=n;for(let t=0;t<8;t++)atRelease=forcing(atRelease,1);
  const durations=[1+v2(3n*atRelease-2n),1+v2(3n*atRelease+1n)];
  assert.equal(Math.min(...durations),1);assert.notEqual(durations[0],durations[1]);
  let atFive,atSixtyNine;
  for(let e=0;e<1024;e++){
    let plane=west|((1n|(BigInt(e)<<1n))<<offset);
    for(let t=0;t<8;t++){assert.equal((plane>>offset)&1n,1n);plane=full(plane);steps++;}
    const side=Number((plane>>(offset+1n))&1n);
    assert.equal(Boolean(side),exceptional.has(e%128));
    if(!side)assert.equal((plane>>(offset+2n))&1n,1n);
    let w=0;while(((plane>>offset)&1n)===0n){plane=full(plane);steps++;w++;assert.ok(w<48);}
    assert.equal(w,durations[side]);
    if(e===5)atFive=w;if(e===69)atSixtyNine=w;
    cases++;rareCases+=side;largest=Math.max(largest,w);
  }
  assert.notEqual(atFive,atSixtyNine);minimumDiffers++;
}
console.log(JSON.stringify({cases,rareCases,steps,largest,minimumDiffers},null,2));
