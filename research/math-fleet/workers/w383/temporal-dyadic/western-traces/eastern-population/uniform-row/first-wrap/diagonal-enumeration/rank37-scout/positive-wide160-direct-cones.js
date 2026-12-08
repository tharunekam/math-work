'use strict';

// Four physical right-front ticks determine twelve output bits from a
// 20-bit cone: eight old sites on the west, then twelve sites of the tile.
const base=2**34;
const phases=[0,4,1870659584,7505707012,10737418240,12608077824,12817793028,13035896832,13463715844,13948157956,15032385540];
function events(rank) {
  const s=new Set([0,2**rank]);
  for(let v=1;v<=rank;v++)s.add(2**v);
  for(let b=0;b<2**rank;b+=base)for(const x of phases)s.add(b+x);
  return [...s].sort((a,b)=>a-b);
}
function prepare(times) {
  const table=new Uint16Array(1<<20);
  for(let u=0;u<table.length;u++) {
    let x=u;
    for(let i=0;i<4;i++) x^=(x<<1)|(x<<2);
    table[u]=(x>>>8)&4095;
  }
  const spine=new Uint8Array(1<<24);
  const requested=new Set(times.map(t=>Math.floor(t/4)%(1<<24))),low=new Map;
  let a=1,b=0;
  for(let j=0;j<spine.length;j++) {
    spine[j]=b>>>24;
    if(requested.has(j))low.set(j,[a>>>0,b>>>0]);
    for(let i=0;i<4;i++) {
      b^=(b<<1)|(b<<2)|(a>>>30)|(a>>>31);a^=(a<<1)|(a<<2);
    }
  }
  if(a!==1||b!==0)throw Error('low front period mismatch');
  return {table,spine,low};
}
function advance(env,state,start,end) {
  const {table,spine}=env;
  const mask=spine.length-1;
  let [a,b,c,d,e,f,g,h]=state;
  for(let t=start/4;t<end/4;t++){
    h=table[(h<<8)|(g>>>4)];
    g=table[(g<<8)|(f>>>4)];
    f=table[(f<<8)|(e>>>4)];
    e=table[(e<<8)|(d>>>4)];
    d=table[(d<<8)|(c>>>4)];
    c=table[(c<<8)|(b>>>4)];
    b=table[(b<<8)|(a>>>4)];
    a=table[(a<<8)|spine[t&mask]];
  }
  return [a,b,c,d,e,f,g,h];
}
function sample(env,state,time,event) {
  const [lo,hi]=env.low.get((time/4)%(1<<24));
  let x=BigInt(lo)|(BigInt(hi)<<32n);
  for(let i=0;i<state.length;i++)x|=BigInt(state[i])<<BigInt(64+12*i);
  for(let t=time;t<event;t++)x^=(x<<1n)|(x<<2n);
  x&=(1n<<160n)-1n;
  let firstWhiteFailure=null,y=x;
  for(let j=0;j<80;j++) {
    if((y>>BigInt(2*j+1))&1n){firstWhiteFailure=j;break;}
    y^=(y<<1n)|(y<<2n);
  }
  return {time:event,state:x.toString(16),firstWhiteFailure};
}
function replay(rank) {
  if(!Number.isInteger(rank)||rank<34||rank>37)throw Error('rank 34..37');
  const times=events(rank),env=prepare(times),out=[];
  let position=0,state=Array(8).fill(0);
  for(const t of times){
    const aligned=t-t%4;
    state=advance(env,state,position,aligned);position=aligned;
    out.push(sample(env,state,position,t));
  }
  return {width:160,tested_odd_columns:80,updates:2**rank,samples:out};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(replay(Number(process.argv[2]||35)),null,2));
