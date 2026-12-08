'use strict';
// Extend an already certified 96-bit base-period orbit by four symbolic bits.
function advance100(env,state,begin,end){
  let a=state[0],b=state[1],c=state[2];const lanes=state.slice(3),{flow,wide,small,compose}=env,mask=flow.length-1;
  for(let t=begin/8;t<end/8;t++){
    let z=wide[(flow[t&mask]<<8)+a];a=z&255;
    z=wide[(z&~255)+b];b=z&255;
    z=small[((z>>>8)<<4)+c];c=z&15;
    const incoming=(z>>>7)<<8;
    for(let i=0;i<lanes.length;i++){
      const s=lanes[i],byte=wide[incoming+(s&255)],nibble=small[((byte>>>8)<<4)+((s>>>8)&15)],g=s>>>12;
      const composite=compose[((nibble>>>7)<<7)+(g&127)]^(g&32640);
      lanes[i]=(byte&255)|((nibble&15)<<8)|(composite<<12);
    }
  }
  return[a,b,c,...lanes];
}
function decode100(env,state,aligned,requested){
  const pair=env.low.get((aligned/8)%env.flow.length);
  return{aligned,requested,lower:(BigInt(pair[0])|(BigInt(pair[1])<<32n)|(BigInt(state[0])<<64n)|(BigInt(state[1])<<72n)|(BigInt(state[2])<<80n)).toString(16),lanes:state.slice(3)};
}
function expandedRow(s,lane,initialTop){
  const code=lane>>>12;let high=0;
  for(let bit=0;bit<4;bit++){
    const mask=(1<<bit)-1,delta=(code>>>(mask+(initialTop&mask)))&1;
    high|=(((initialTop>>>bit)&1)^delta)<<bit;
  }
  let b=BigInt('0x'+s.lower)|(BigInt((lane&4095)+(high<<12))<<84n);
  for(let i=s.aligned;i<s.requested;i++)b^=(b<<1n)|(b<<2n);
  return b&((1n<<100n)-1n);
}
function shortIndependent(table){
  const times=[0,1,2,3,5,7,8,10,17,31,32,46,127,256,377,613,1000,1273,2000,3002,4096],env=table.environment(times);
  const labels=Array.from({length:24},(_,i)=>(i*641+i*i*37+11)%4096);
  if(new Set(labels).size!==labels.length)throw Error('duplicate low label');
  const scalar=labels.flatMap(x=>Array.from({length:16},(_,v)=>1n|(BigInt(x+4096*v)<<84n)));
  const mask=(1n<<100n)-1n;let position=0,step=0,data=[0,0,0,...labels],checks=0;
  for(const t of times){
    for(;step<t;step++)for(let i=0;i<scalar.length;i++)scalar[i]=(scalar[i]^((scalar[i]<<1n)|(scalar[i]<<2n)))&mask;
    const al=t-t%8;data=advance100(env,data,position,al);position=al;
    const s=decode100(env,data,al,t);
    labels.forEach((_,i)=>{for(let v=0;v<16;v++){if(expandedRow(s,s.lanes[i],v)!==scalar[16*i+v])throw Error('bad state '+[i,v,t]);checks++;}});
  }
  return{width:100,max_steps:4096,initial_rows:scalar.length,distinct_times:times.length,matches:checks};
}

function baseTimes(rec){
  const period=2**36;
  const previous=rec.results.find(row=>row.rank===41);
  if(rec.width!==96||!previous||rec.period<2**40)throw Error('needed a verified 96-bit orbit');
  return [...new Set([0,period,...previous.residues.map(u=>u%period)])].sort((a,b)=>a-b);
}
function replay100(table,rec,group,begin,prior,end=2**36){
  const bases=rec.states_at_base_periods.slice(0,-1),starts=bases.slice(group*4,group*4+4);
  if(new Set(bases).size!==bases.length||!starts.length)throw Error('bad base phases');
  const times=baseTimes(rec),env=table.environment(times);
  if(prior&&(String(starts)!==String(prior.lane_starts)||prior.time!==begin))throw Error('different orbit');
  let state=prior?prior.state:[0,0,0,...starts],at=begin,snapshots=prior?[...prior.snapshots]:[];
  for(const requested of times){
    const aligned=requested-requested%8;
    if(aligned<at||aligned>end||snapshots.some(x=>x.requested===requested))continue;
    state=advance100(env,state,at,aligned);at=aligned;
    snapshots.push(decode100(env,state,at,requested));
  }
  state=advance100(env,state,at,end);
  return{width:100,time:end,lane_starts:starts,state,snapshots};
}
function analyze100(rec,shards){
  const base=2**36,times=baseTimes(rec),tiles=new Map;
  for(const sh of shards){
    if(sh.time!==base||sh.width!==100)throw Error('incomplete');
    for(let i=0;i<sh.lane_starts.length;i++){
      const byte=sh.lane_starts[i];
      if(tiles.has(byte))throw Error('duplicate suffix');
      tiles.set(byte,new Map(sh.snapshots.map(s=>[s.requested,[s,s.lanes[i]]])));
    }
  }
  if(tiles.size!==rec.states_at_base_periods.length-1)throw Error('incomplete 96-bit orbit');
  function at(t,suffix){const [s,lane]=tiles.get(suffix%4096).get(t);return expandedRow(s,lane,Math.floor(suffix/4096));}
  const states=[0],old=rec.states_at_base_periods.slice(0,-1);
  for(let i=0;i<old.length*16;i++){
    const v=at(base,states[i]);if((v&((1n<<84n)-1n))!==1n)throw Error('low block');
    const next=Number(v>>84n);
    if(next%4096!==old[(i+1)%old.length])throw Error('low return');
    states.push(next);if(next===0)break;
  }
  if(states.at(-1)!==0||new Set(states.slice(0,-1)).size!==states.length-1)throw Error('no exact orbit');
  const physical=n=>at(n%base,states[Math.floor(n/base)%(states.length-1)]);
  const fullPeriod=(states.length-1)*base,reported=Math.log2(fullPeriod),oldPhases=rec.results.find(q=>q.rank===41).residues,out=[];
  for(let r=41;r<=Math.max(41,reported);r++){
    const diff=physical(2**r)^1n;let e=0;while(e<100&&!(diff&(1n<<BigInt(e))))e++;
    const tests=Math.floor(e/2),rows=[];
    for(let i=0;i<2**(r-41);i++)for(const x of oldPhases){
      const n=x+i*2**41;let v=physical(n),ok=true;
      for(let j=0;j<tests;j++){
        if(v&(1n<<BigInt(2*j+1))){ok=false;break;}
        v^=(v<<1n)|(v<<2n);
      }
      if(ok)rows.push(n);
    }
    out.push({rank:r,firstDifferingWithin100:e===100?null:e,oddTests:tests,residues:rows.sort((a,b)=>a-b)});
  }
  return {width:100,base_period:base,period:fullPeriod,states_at_base_periods:states,results:out};
}
if(typeof module!=='undefined')module.exports={advance100,decode100,expandedRow,replay100,analyze100};
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs'),read=p=>JSON.parse(fs.readFileSync(p,'utf8')),table=require('./front-transfer-table.js');
  if(process.argv[2]==='short')console.log(JSON.stringify(shortIndependent(table),null,2));
  else if(process.argv[2]==='merge')console.log(JSON.stringify(analyze100(read(process.argv[3]),process.argv.slice(4).map(read)),null,2));
  else console.log(JSON.stringify(replay100(table,read(process.argv[2]),Number(process.argv[3]),0,null),null,2));
}
