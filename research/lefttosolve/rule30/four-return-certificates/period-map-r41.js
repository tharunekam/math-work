'use strict';
const T=2**36, oldP=2**40;
const baseStarts=[0,9,236,29,64,73,172,221,128,137,108,157,192,201,44,93];
const oldPhases=[0,4,30643585028,68719476740,120259084288,120259084292,137438953476,202926718980,257698037764,305521491972,343597383680,377957122052,395136991232,395136991236,515396075524,532575944708,618475290624,652835028996,721554505728,790273982468,807453851648,824633720832,824633720836,893353197572,962072674308,996432412672,1027560439812,1082331758592];
function times() {
  return [...new Set([0,T,...oldPhases.map(n=>n%T)])].sort((a,b)=>a-b);
}
function advance96(env,state,begin,end){
  let a=state[0],b=state[1],c=state[2];
  const lanes=state.slice(3),{wide,small,compose,flow}=env,mask=flow.length-1;
  for(let t=begin/8;t<end/8;t++){
    let z=wide[flow[t&mask]*256+a];a=z&255;
    z=wide[(z&~255)+b];b=z&255;
    z=small[(z>>>8)*16+c];c=z&15;
    const driver=(z>>>7)*256;
    for(let i=0;i<lanes.length;i++){
      const before=lanes[i],next=wide[driver+(before&255)],g=before>>>8;
      lanes[i]=(next&255)|((compose[(next>>>8)*128+(g&127)]^(g&32640))<<8);
    }
  }
  return [a,b,c,...lanes];
}
function capture(env,state,aligned,requested){
  const [a,b]=env.low.get((aligned/8)%env.flow.length);
  let low=BigInt(a)|(BigInt(b)<<32n)|(BigInt(state[0])<<64n)|(BigInt(state[1])<<72n)|(BigInt(state[2])<<80n);
  return {requested,aligned,lower:low.toString(16),group:state.slice(3)};
}
function highNibble(code,input){
  let out=input;for(let j=0;j<4;j++)out^=((code>>>((1<<j)-1+(input&((1<<j)-1))))&1)<<j;
  return out;
}
function mergeAndAnalyze(shards){
  const ts=times(),map=new Map;
  for(const t of ts){let snap=null;const lanes=new Map;
    for(const cp of shards){
      if(cp.time!==T)throw Error('unfinished shard');
      const s=cp.snapshots.find(z=>z.requested===t);if(!s)throw Error('missing partial map');
      if(snap&&(s.lower!==snap.lower||s.aligned!==snap.aligned))throw Error('lower-spine mismatch');snap=s;
      cp.lane_starts.forEach((x,i)=>{if(lanes.has(x))throw Error('repeated input byte');lanes.set(x,s.group[i]);});
    }
    if(lanes.size!==new Set(baseStarts).size)throw Error('missing initial data');
    map.set(t,{...snap,lanes});
  }
  function at(s,x){
    const g=s.lanes.get(x&255);if(g===undefined)throw Error('unseen orbit start');
    let v=BigInt('0x'+s.lower)|(BigInt((g&255)|(highNibble(g>>>8,x>>>8)<<8))<<84n);
    for(let j=s.aligned;j<s.requested;j++)v^=(v<<1n)|(v<<2n);
    return v&((1n<<96n)-1n);
  }
  const last=map.get(T);
  if(last.lower!=='1')throw Error('84-bit period');
  const states=[0];
  for(let h=0;h<256;h++){
    let next=Number(at(last,states.at(-1))>>84n);
    if((next&255)!==baseStarts[(h+1)%baseStarts.length])throw Error('underlying 92-bit rank-40 orbit');
    states.push(next);if(next===0)break;
  }
  if(states.at(-1)!==0)throw Error('96-bit orbit did not close');
  const cycle=states.length-1;
  const physical=n=>at(map.get(n%T),states[Math.floor(n/T)%cycle]);
  const results=[];
  for(let r=40;r<=Math.max(41,36+Math.log2(cycle));r++){
    const P=2**r,v=physical(P)^1n;
    let j=0;while(j<96&&((v>>BigInt(j))&1n)===0n)j++;
    const tests=Math.floor(j/2),phases=[];
    for(let k=0;k<P;k+=oldP)for(const b of oldPhases){
      const n=k+b;if(n>=P)continue;
      let v=physical(n),ok=true;
      for(let t=0;t<tests;t++){if((v>>BigInt(2*t+1))&1n){ok=false;break;}v^=(v<<1n)|(v<<2n);}
      if(ok)phases.push(n);
    }
    phases.sort((a,b)=>a-b);results.push({rank:r,firstDifferingWithin96:j===96?null:j,oddTests:tests,residues:phases});
  }
  return {width:96,base_period:T,period:cycle*T,states_at_base_periods:states,results};
}
function replay(api,index){
  const ts=times(),env=api.environment(ts),lane_starts=baseStarts.slice(8*index,8*(index+1));
  if(lane_starts.length!==8)throw Error('use shard 0 or 1');
  let position=0,state=[0,0,0,...lane_starts];const snapshots=[];
  for(const t of ts){const q=t-t%8;state=advance96(env,state,position,q);position=q;snapshots.push(capture(env,state,q,t));}
  return {time:T,lane_starts,state,snapshots};
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs');
  if(process.argv[2]==='merge')console.log(JSON.stringify(mergeAndAnalyze(process.argv.slice(3).map(p=>JSON.parse(fs.readFileSync(p,'utf8')))),null,2));
  else console.log(JSON.stringify(replay(require('./front-transfer-table.js'),Number(process.argv[2])),null,2));
}
