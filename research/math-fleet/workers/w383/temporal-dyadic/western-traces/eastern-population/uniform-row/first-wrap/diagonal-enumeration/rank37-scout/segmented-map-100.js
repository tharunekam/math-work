'use strict';
const chunk=2**32;
function lowAt(rec,start){
  const slot=rec.lane_starts.indexOf(start&255);
  if(slot<0)throw Error('missing old lane');
  const action=rec.state[3+slot],code=action>>>8,input=start>>>8;
  let out=input;
  for(let j=0;j<4;j++)out^=((code>>((1<<j)-1+input%2**j))&1)<<j;
  return (action&255)+(out<<8);
}
function segment(tables,upper,times,index,begin,end,starts){
  const lo=index*chunk,hi=lo+chunk;
  if(begin.time!==lo||end.time!==hi)throw Error('different source segment');
  const sampleTimes=[...new Set([lo,hi,...times.filter(q=>lo<q&&q<=hi)])].sort((a,b)=>a-b);
  const env=tables.environment(sampleTimes);
  let state=[...begin.state.slice(0,3),...starts.map(x=>lowAt(begin,x))],at=lo;
  const samples=[];
  for(const q of sampleTimes){
    const t=q-q%8;state=upper.advance100(env,state,at,t);at=t;
    samples.push(upper.decode100(env,state,t,q));
  }
  if(String(state.slice(0,3))!==String(end.state.slice(0,3))||
      starts.some((x,i)=>(state[i+3]&4095)!==lowAt(end,x)))throw Error('failed 96-bit old endpoint');
  return{index,lo,hi,starts,samples};
}
function unite(upper,segs){
  segs=segs.slice().sort((a,b)=>a.index-b.index);
  if(segs.length!==16||segs.some((s,i)=>s.index!==i||s.lo!==i*chunk||s.hi!==(i+1)*chunk||String(s.starts)!==String(segs[0].starts)))throw Error('incomplete segments');
  const starts=segs[0].starts,channels=new Map(starts.map(x=>[x,new Map()]));
  let composed=starts.map(()=>Array.from({length:16},(_,v)=>v));
  for(const s of segs){
    if(s.samples[0].requested!==s.lo||s.samples.at(-1).requested!==s.hi)throw Error('cut endpoints');
    for(const q of s.samples)for(let i=0;i<starts.length;i++){
      const a=composed[i].map(v=>upper.expandedRow(q,q.lanes[i],v)),tab=channels.get(starts[i]);
      const old=tab.get(q.requested);if(old&&a.some((x,j)=>x!==old[j]))throw Error('composition at a shared endpoint');
      tab.set(q.requested,a);
    }
    composed=starts.map(x=>channels.get(x).get(s.hi).map(v=>Number(v>>96n)));
  }
  return channels;
}
function initialOrbit(upper,intervals,rank40){
  const T=2**36,tabs=unite(upper,intervals),blockStarts=[0],rows=[];
  const starts=intervals[0].starts;
  for(let i=0;i<starts.length;i++){
    const suffix=blockStarts.at(-1),low=suffix%4096,high=suffix>>>12;
    if(low!==starts[i])throw Error('different physical low orbit');
    const tab=tabs.get(low);
    for(const m of rank40.filter(x=>i*T<=x&&x<(i+1)*T)){
      let v=tab.get(m%T)[high],n=0;const hex=v.toString(16);
      for(;n<50;n++){if((v>>BigInt(2*n+1))&1n)break;v^=(v<<1n)|(v<<2n);}
      rows.push({half_size:m,state:hex,first_failure_in_100:n<50?n:null});
    }
    blockStarts.push(Number(tab.get(T)[high]>>84n));
  }
  return{width:100,block_starts:blockStarts,through:starts.length*T-1,rows};
}
if(typeof module!=='undefined')module.exports={segment,unite,initialOrbit};

if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs'),read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
  const upper=require('./period-map-100.js'),table=require('./front-transfer-table.js');
  const request=read(process.argv[3]);
  if(process.argv[2]==='segment'){
    const zero={time:0,lane_starts:request.inputs,state:[0,0,0,...request.inputs]};
    const begin=request.index===0?zero:read(request.begin);
    console.log(JSON.stringify(segment(table,upper,request.times,request.index,begin,read(request.end),request.starts)));
  }else if(process.argv[2]==='merge'){
    const results=process.argv.slice(4).map(p=>read(p).segment);
    console.log(JSON.stringify(initialOrbit(upper,results,request.rank40),null,2));
  }else throw Error('use segment or merge');
}
