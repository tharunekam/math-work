'use strict';

// Compact ternary transfer on the 160-column physical right front.
const base=2**34;
const phases=[0,4,1870659584,7505707012,10737418240,12608077824,12817793028,13035896832,13463715844,13948157956,15032385540];
function events(rank) {
  const s=new Set([0,2**rank]);
  for(let v=1;v<=rank;v++)s.add(2**v);
  for(let b=0;b<2**rank;b+=base)for(const x of phases)s.add(b+x);
  return [...s].sort((a,b)=>a-b);
}
// All ternary boundary words from a six-site physical strip over eight ticks.
// Its western boundary is allowed to supply any ternary word. This finite
// superset also contains the eastern output of every wider physical strip.
function transferOne(width,pattern,state) {
  const mask=(1<<width)-1;
  let out=0,weight=1;
  for(let k=0;k<8;k++){
    out+=Math.min(2,state>>>(width-2))*weight;
    const d=pattern%3;
    state=(state^((state<<1)|(state<<2)|(d===2?3:d)))&mask;
    pattern=(pattern/3)|0;weight*=3;
  }
  return [state,out];
}
function prepare(times) {
  const outs=new Set;
  for(let pat=0;pat<6561;pat++)for(let block=0;block<64;block++)
    outs.add(transferOne(6,pat,block)[1]);
  const words=[...outs].sort((a,b)=>a-b),id=new Int16Array(6561).fill(-1);
  if(words.length!==548)throw Error('wrong boundary language');
  words.forEach((w,i)=>{id[w]=i;});
  const table=new Uint32Array(words.length*256);
  for(let i=0;i<words.length;i++)for(let x=0;x<256;x++){
    const [state,out]=transferOne(8,words[i],x);
    if(id[out]<0)throw Error('nonclosed eight-cell output');
    table[i*256+x]=id[out]*256+state;
  }
  const spine=new Uint16Array(1<<23);
  const requested=new Set(times.map(t=>Math.floor(t/8)%(1<<23))),low=new Map;
  let a=1,b=0;
  for(let j=0;j<spine.length;j++) {
    let pat=0,weight=1;
    if(requested.has(j))low.set(j,[a>>>0,b>>>0]);
    for(let i=0;i<8;i++) {
      pat+=Math.min(2,b>>>30)*weight;weight*=3;
      b^=(b<<1)|(b<<2)|(a>>>30)|(a>>>31);a^=(a<<1)|(a<<2);
    }
    if(id[pat]<0)throw Error('unrepresented spine output');
    spine[j]=id[pat];
  }
  if(a!==1||b!==0)throw Error('low front period mismatch');
  return {table,spine,low};
}
function advance(env,state,start,end) {
  const {table,spine}=env;
  const mask=spine.length-1;
  let [a,b,c,d,e,f,g,h,i,j,k,l]=state;
  for(let t=start/8;t<end/8;t++){
    let y=table[(spine[t&mask]<<8)|a];a=y&255;
    y=table[(y&~255)|b];b=y&255;
    y=table[(y&~255)|c];c=y&255;
    y=table[(y&~255)|d];d=y&255;
    y=table[(y&~255)|e];e=y&255;
    y=table[(y&~255)|f];f=y&255;
    y=table[(y&~255)|g];g=y&255;
    y=table[(y&~255)|h];h=y&255;
    y=table[(y&~255)|i];i=y&255;
    y=table[(y&~255)|j];j=y&255;
    y=table[(y&~255)|k];k=y&255;
    y=table[(y&~255)|l];l=y&255;
  }
  return [a,b,c,d,e,f,g,h,i,j,k,l];
}
function sample(env,state,time,event) {
  const [lo,hi]=env.low.get((time/8)%(1<<23));
  let x=BigInt(lo)|(BigInt(hi)<<32n);
  for(let i=0;i<state.length;i++)x|=BigInt(state[i])<<BigInt(64+8*i);
  for(let t=time;t<event;t++)x^=(x<<1n)|(x<<2n);
  x&=(1n<<160n)-1n;
  let firstWhiteFailure=null,y=x;
  for(let j=0;j<80;j++) {
    if((y>>BigInt(2*j+1))&1n){firstWhiteFailure=j;break;}
    y^=(y<<1n)|(y<<2n);
  }
  return {time:event,state:x.toString(16),firstWhiteFailure};
}

// All rank-40 candidates in the next dyadic half-size interval.
const newCandidates=[305521491972,343597383680,377957122052,395136991232,395136991236,515396075524,532575944708];
function continuedSchedule() {
  const times=new Set([2**38,...newCandidates]);
  for(let t=2**38+2**33;t<=2**39;t+=2**33)times.add(t);
  return [...times].sort((a,b)=>a-b);
}
function stepContinuation(env,prior,stop) {
  const times=continuedSchedule(),result=[...prior.samples];let state=prior.state,at=prior.time;
  if(at%8!==0||stop%8!==0||stop<at)throw Error('aligned block required');
  for(const t of times.filter(t=>t>prior.time&&t<=stop)) {
    const aligned=t-t%8;
    state=advance(env,state,at,aligned);at=aligned;
    result.push(sample(env,state,at,t));
  }
  state=advance(env,state,at,stop);
  return {width:160,time:stop,state,samples:result};
}
if(typeof module!=='undefined'&&require.main===module) {
  const fs=require('node:fs'),old=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
  const stop=Number(process.argv[3]||2**39);
  if(old.time<2**38 || old.width!==160 || stop>2**39)throw Error('outside source domain');
  const res=stepContinuation(prepare(continuedSchedule()),old,stop);console.log(JSON.stringify(res));
}
