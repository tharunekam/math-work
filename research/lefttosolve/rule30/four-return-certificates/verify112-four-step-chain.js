'use strict';
const block=2**32;
const modulus=(1n<<112n)-1n;
// Independent four-tick cone on twelve-bit tiles with an eight-bit incoming boundary.
function makeClock(times){
  const table=new Uint16Array(2**20),clock=new Uint8Array(2**24),rows=new Map();
  for(let i=0;i<table.length;i++){
    let bits=i;for(let tick=0;tick<4;tick++)bits^=(bits<<1)|(bits<<2);
    table[i]=(bits>>>8)&4095;
  }
  const need=new Set(times.map(t=>Math.floor(t/4)%clock.length));let a=1,b=0;
  for(let i=0;i<clock.length;i++){
    if(need.has(i))rows.set(i,BigInt(a>>>0)|(BigInt(b>>>0)<<32n));
    clock[i]=b>>>24;
    for(let s=0;s<4;s++){b^=(b<<1)|(b<<2)|(a>>>30)|(a>>>31);a^=(a<<1)|(a<<2);}
  }
  if(a!==1||b!==0)throw Error('unexpected low prefix return');
  return{table,clock,rows};
}
function advance(env,u,lo,hi){
  let [a,b,c,d]=u;const {table,clock}=env,mask=clock.length-1;
  for(let t=lo/4;t<hi/4;t++){
    d=table[(d<<8)|(c>>>4)];c=table[(c<<8)|(b>>>4)];
    b=table[(b<<8)|(a>>>4)];a=table[(a<<8)|clock[t&mask]];
  }
  return[a,b,c,d];
}
function checkBlock(wide,env,index){
  const lo=index*block,hi=lo+block,samples=wide.samples.filter(x=>lo<=x.time&&x.time<=hi);
  if(samples[0].time!==lo||samples.at(-1).time!==hi)throw Error('missing boundary');
  const raw=BigInt('0x'+samples[0].state)&modulus;
  let state=[0,1,2,3].map(i=>Number((raw>>BigInt(64+i*12))&4095n)),at=lo;
  const checks=[];
  function tick(x){return (x^((x<<1n)|(x<<2n)))&modulus;}
  for(const s of samples){
    const aligned=s.time-s.time%4;
    state=advance(env,state,at,aligned);at=aligned;
    let x=env.rows.get((aligned/4)%env.clock.length);
    for(let i=0;i<4;i++)x|=BigInt(state[i])<<BigInt(64+12*i);
    for(let t=aligned;t<s.time;t++)x=tick(x);
    if(x!==(BigInt('0x'+s.state)&modulus))throw Error('physical checkpoint '+s.time);
    let v=x,first=null;for(let j=0;j<56;j++){if((v>>BigInt(2*j+1))&1n){first=j;break;}v=tick(v);}
    if(first!==(s.firstWhiteFailure!==null&&s.firstWhiteFailure<56?s.firstWhiteFailure:null))throw Error('gate '+s.time);
    checks.push([s.time,x.toString(16),first]);
  }
  return{index,lo,hi,checks};
}
function verifyChain(wide,blocks){
  const seen=new Map(),rows=new Map();
  for(const b of blocks){
    if(seen.has(b.index)||b.lo!==b.index*block||b.hi!==b.lo+block)throw Error('bad interval');
    seen.set(b.index,b);for(const [t,x,j] of b.checks){
      if(rows.has(t)&&JSON.stringify(rows.get(t))!==JSON.stringify([x,j]))throw Error('boundary disagreement');
      rows.set(t,[x,j]);}
  }
  if(seen.size!==wide.time/block||rows.get(0)?.[0]!=='1')throw Error('incomplete seed return');
  for(let i=0;i<seen.size;i++){
    const b=seen.get(i);if(!b||b.checks[0][0]!==b.lo||b.checks.at(-1)[0]!==b.hi)throw Error('gap');
  }
  if(rows.size!==wide.samples.length)throw Error('missing sample');
  return{bits:112,blocks:seen.size,ticks:wide.time,physical_samples:rows.size,rank40_candidate_witness:rows.get(202926718980)};
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('fs'),read=p=>JSON.parse(fs.readFileSync(p,'utf8')),wide=read(process.argv[2]);
  if(process.argv[3]==='merge')console.log(JSON.stringify(verifyChain(wide,process.argv.slice(4).flatMap(p=>read(p).blocks)),null,2));
  else {const env=makeClock(wide.samples.map(i=>i.time));console.log(JSON.stringify({blocks:process.argv.slice(3).map(k=>checkBlock(wide,env,Number(k)))},null,2));}
}