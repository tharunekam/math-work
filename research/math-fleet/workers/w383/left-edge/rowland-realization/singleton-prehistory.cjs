"use strict";
const assert=require("node:assert/strict");
const width=87868, choices="01", period=32;
const words=new Uint32Array(width);
words[0]=0xffffffff;
let a=0,b=1,p=1,used=0;
for(let col=1;col<width;++col) {
  const walk=first=>{
    let x=first,w=0;
    for(let t=0;t<p;++t) {
      w|=x<<t;
      x=((a>>>t)&1)^(((b>>>t)&1)|x);
    }
    return [w>>>0,x];
  };
  const [z,ez]=walk(0),[o,eo]=walk(1);
  let w;
  if(ez===eo) w=ez?o:z;
  else if(ez) {
    assert(p<32);
    a=(a|(a<<p))>>>0;b=(b|(b<<p))>>>0;
    w=(z|(o<<p))>>>0;p*=2;
  } else {
    assert(used<choices.length);
    w=choices[used++]==="1"?o:z;
  }
  let v=w;
  for(let q=p;q<period;q*=2)v=(v|(v<<q))>>>0;
  words[col]=v;
  a=b;b=w;
}
assert.equal(used,2);
assert.equal(p,32);
assert.equal(a,0);
assert.equal(b,204731340);
const phase=26, singletonWord=((b>>>phase)|(b<<(32-phase)))>>>0;
assert.equal(singletonWord,217903875);

const table=Array.from({length:2},(_,y)=>Array.from({length:16},(_,set)=>{
  let out=0;
  for(let pair=0;pair<4;++pair) if((set>>>pair)&1) {
    const middle=pair>>>1, right=pair&1, left=y^(middle|right);
    out|=1<<((left<<1)|middle);
  }
  return out;
}));
const depths=[];
for(let phaseIndex=0;phaseIndex<32;phaseIndex++) {
  let known=width,depth=0;
  for(;;) {
    const ph=(phaseIndex-depth)&31;
    let set=15,j=known-1;
    while(j>=2 && (set&(set-1))) {
      set=table[(words[j]>>>ph)&1][set];
      --j;
    }
    if(set&(set-1))break;
    known=j+1;++depth;
  }
  depths.push(depth);
}
assert.equal(depths[phase],8005);

function realize(trace,controls) {
  assert(/^[01]*$/.test(trace)&&/^[01]*$/.test(controls));
  assert.equal(trace.length,controls.length);
  assert(trace.length<=depths[phase]);
  let row=Uint8Array.from(words,w=>(w>>>phase)&1),prev=new Uint8Array(width);
  for(let t=trace.length-1;t>=0;--t) {
    prev[width-1]=Number(trace[t]);
    prev[width-2]=Number(controls[t]);
    for(let j=width-1;j>=2;--j) prev[j-2]=row[j]^(prev[j-1]|prev[j]);
    assert.equal(prev[0],row[0]);
    assert.equal(prev[0]|prev[1],row[1]);
    [prev,row]=[row,prev];
  }
  assert.equal(row[0],1);
  return BigInt("0b"+Array.from(row).reverse().join("")).toString(16);
}

if(process.argv.length===2) {
  console.log(JSON.stringify({width,phase,singletonAge:117324,singletonWord,depths},null,2));
} else {
  assert.equal(process.argv.length,4,"pass both the binary trace and the auxiliary control word");
  console.log(realize(process.argv[2],process.argv[3]));
}
