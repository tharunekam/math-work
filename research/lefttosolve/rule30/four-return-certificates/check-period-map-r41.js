'use strict';
function imagesFromTriangularCode(code) {
  let images=[0];
  for(let bit=0;bit<4;bit++){
    const count=images.length,next=Array(2*count);
    for(let prefix=0;prefix<count;prefix++){
      const toggled=(code>>(count-1+prefix))&1;
      next[prefix]=images[prefix]+count*toggled;
      next[prefix+count]=images[prefix]+count*(1-toggled);
    }
    images=next;
  }
  if(new Set(images).size!==16) throw Error('malformed permutation');
  return images;
}
function scalarMapTest(table,model) {
  const testTimes=[0,1,2,3,4,7,8,15,16,31,32,61,127,128,251,255,509,1027,2047,2048,4093,4096];
  const mask=(1n<<96n)-1n,env=table.environment(testTimes);
  const starts=[0,9,236,29,64,73,172,221,128,137,108,157,192,201,44,93];
  const initial=[];
  for(const b of starts) for(let n=0;n<16;n++) initial.push(1n|(BigInt(b+(256*n))<<84n));
  let scalar=initial.slice(),ticks=0,aligned=0,compressed=[0,0,0,...starts],count=0;
  const step=x=>(x^((x<<1n)|(x<<2n)))&mask;
  for(const time of testTimes){
    while(ticks<time){scalar=scalar.map(step);ticks++;}
    const a=time-time%8;
    compressed=model.advance96(env,compressed,aligned,a);aligned=a;
    const s=model.capture(env,compressed,a,time);
    for(let i=0;i<starts.length;i++){
      const coeff=s.group[i],images=imagesFromTriangularCode(coeff>>>8);
      for(let n=0;n<16;n++){
        let q=BigInt('0x'+s.lower)|(BigInt((coeff&255)+256*images[n])<<84n);
        for(let t=a;t<time;t++) q=step(q);
        if(q!==scalar[16*i+n]) throw Error('direct mismatch at '+[time,i,n]);
        count++;
      }
    }
  }
  return {bits:96,ticks:4096,initial_conditions:initial.length,distinct_times:testTimes.length,physical_state_comparisons:count};
}
function checkFullShards(shards,wide) {
  const period=2**36,old=2**40,mask=(1n<<96n)-1n,partial=new Map,initialBytes=new Set;
  for(const s of shards){
    if(s.time!==period)throw Error('incomplete period');
    for(const b of s.lane_starts) {
      if(initialBytes.has(b))throw Error('duplicate lane');initialBytes.add(b);
    }
    for(const {requested,aligned,lower,group} of s.snapshots){
      if(!partial.has(requested))partial.set(requested,new Map);
      for(let i=0;i<s.lane_starts.length;i++){
        const b=s.lane_starts[i],code=group[i],imgs=imagesFromTriangularCode(code>>>8);
        const all=imgs.map(high=>{
          let bits=BigInt('0x'+lower)|(BigInt((code&255)+high*256)<<84n);
          for(let t=aligned;t<requested;t++)bits=(bits^((bits<<1n)|(bits<<2n)))&mask;
          return bits;
        });
        partial.get(requested).set(b,all);
      }
    }
  }
  const at=(remain,bytes)=>partial.get(remain).get(bytes%256)[Math.floor(bytes/256)];
  const orbit=[],used=new Set;let suffix=0;
  do {
    if(used.has(suffix)||used.size>=4096)throw Error('bad orbit');
    orbit.push(suffix);used.add(suffix);
    const x=at(period,suffix);if((x&((1n<<84n)-1n))!==1n)throw Error('lower endpoint');
    suffix=Number(x>>84n);
  }while(suffix);
  const nToRow=n=>at(n%period,orbit[Math.floor(n/period)%orbit.length]);
  let confirmed=0;
  for(const s of wide.samples){
    if(!partial.has(s.time%period))continue;
    if((BigInt('0x'+s.state)&mask)!==nToRow(s.time))throw Error('physical mismatch '+s.time);
    confirmed++;
  }
  const out=[];
  for(let r=40;r<=Math.max(41,36+Math.log2(orbit.length));r++){
    const row=nToRow(2**r)^1n;
    let t=0;while(t<96&&!(row&(1n<<BigInt(t))))t++;
    const tests=Math.floor(t/2),passing=[];
    for(let i=0;i<2**(r-36);i++)for(const offset of partial.keys()){
      if(offset===period)continue;
      const n=i*period+offset;
      let v=nToRow(n),good=true;
      for(let j=0;j<tests;j++){
        if((v>>BigInt(j+j+1))%2n!==0n)good=false;
        v=(v^((v<<1n)|(v<<2n)))&mask;
      }
      if(good)passing.push(n);
    }
    passing.sort((u,v)=>u-v);
    out.push({rank:r,firstDifferingWithin96:t===96?null:t,oddTests:tests,residues:passing});
  }
  return {width:96,base_period:period,period:orbit.length*period,states_at_base_periods:[...orbit,0],direct_samples:confirmed,results:out};
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs'),vm=require('node:vm'),read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
  const tool=file=>vm.runInNewContext(fs.readFileSync(file,'utf8')+'\n;({advance96,capture})');
  const out=process.argv[2]==='short'?scalarMapTest(require('./front-transfer-table.js'),tool('./period-map-r41.js')):
    checkFullShards([read(process.argv[2]),read(process.argv[3])],read(process.argv[4]));
  console.log(JSON.stringify(out,null,2));
}
