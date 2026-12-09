'use strict';

// Single-period physical computation. Bits 0..83 return after 2^36 ticks.
// The four immediately following bits traverse four starting values; the
// code represents all 16 possible values of bits 88..91 at each such start.
const period=2**36, priorPeriod=2**37;
const priorPhases=[0,4,30643585028,32212254724,34359738368,51539607552,51539607556,65487765508,68719476736,68719476740,83751862276,100931731460,103079215108,120259084288,120259084292];
const lowStarts=[0,9,12,5,13]; // The closing transition is verified explicitly.
function targets() {
  return [...new Set([0,period,...priorPhases.map(n=>n%period)])].sort((x,y)=>x-y);
}
function transfer(w,pat,x) {
  const mask=(1<<w)-1;
  let out=0,weight=1;
  for(let i=0;i<8;i++){
    out+=Math.min(2,x>>>(w-2))*weight;weight*=3;
    const d=pat%3;pat=(pat/3)|0;
    x=(x^((x<<1)|(x<<2)|(d===2 ? 3 : d)))&mask;
  }
  return [out,x];
}
function codePerm(code,x,depth=4) {
  let z=x;
  for(let j=0;j<depth;j++){
    const prefix=x&((1<<j)-1);
    z^=((code>>>((1<<j)-1+prefix))&1)<<j;
  }
  return z;
}
function groupProduct(g,f) {
  // Return the code of g after f. Each output bit has form x_j XOR
  // a Boolean function of the j lower input bits.
  let out=0;
  for(let j=0;j<4;j++)for(let x=0;x<1<<j;x++)
    out|=((codePerm(g,codePerm(f,x))>>>j)&1)<<((1<<j)-1+x);
  return out;
}
function environment(times) {
  const words=new Set;
  for(let pat=0;pat<3**8;pat++)for(let x=0;x<16;x++)words.add(transfer(4,pat,x)[0]);
  const alphabet=[...words].sort((a,b)=>a-b),id=new Int16Array(3**8).fill(-1);
  if(alphabet.length!==662)throw Error('physical word count');
  alphabet.forEach((w,i)=>{id[w]=i;});
  const wide=new Uint32Array(256*662),small=new Uint32Array(16*662),compose=new Uint16Array(128*662);
  for(let i=0;i<alphabet.length;i++){
    const w=alphabet[i];
    for(let x=0;x<256;x++){
      const [out,y]=transfer(8,w,x);
      if(id[out]<0)throw Error('eight-site word outside the alphabet');
      wide[i*256+x]=id[out]*256+y;
    }
    let g=0;
    for(let x=0;x<16;x++){
      const [out,y]=transfer(4,w,x);
      if(id[out]<0)throw Error('four-site word outside the alphabet');
      small[i*16+x]=id[out]*128+y;
    }
    for(let j=0;j<4;j++)for(let x=0;x<1<<j;x++)
      g|=((small[i*16+x]>>>j)&1)<<((1<<j)-1+x);
    for(let x=0;x<16;x++)if(codePerm(g,x)!==(small[i*16+x]&15))throw Error('unitriangular code');
    for(let f=0;f<128;f++)compose[i*128+f]=groupProduct(g,f);
  }
  const flow=new Uint16Array(1<<23),low=new Map,want=new Set(times.map(t=>Math.floor(t/8)%(1<<23)));
  let a=1,b=0;
  for(let t=0;t<flow.length;t++){
    if(want.has(t))low.set(t,[a>>>0,b>>>0]);
    let pat=0,weight=1;
    for(let j=0;j<8;j++){
      pat+=weight*Math.min(2,b>>>30);weight*=3;
      b^=(b<<1)|(b<<2)|(a>>>30)|(a>>>31);a^=(a<<1)|(a<<2);
    }
    if(id[pat]<0)throw Error('clock output');flow[t]=id[pat];
  }
  if(a!==1||b!==0)throw Error('low spine period');
  return {wide,small,compose,flow,low};
}
function initial(){return [0,0,0,...lowStarts];}
function walk(env,state,from,to) {
  let [a,b,c,s0,s1,s2,s3,s4]=state;
  const {wide,small,compose,flow}=env,mask=flow.length-1;
  for(let t=from/8;t<to/8;t++){
    let y=wide[flow[t&mask]*256+a];a=y&255;
    y=wide[(y&~255)+b];b=y&255;
    y=small[(y>>>8)*16+c];c=y&15;
    const input=(y>>>7)*16;
    let w=small[input+(s0&15)];
    s0=(w&15)|((compose[(w&~127)+((s0>>>4)&127)]^((s0>>>4)&32640))<<4);
    w=small[input+(s1&15)];
    s1=(w&15)|((compose[(w&~127)+((s1>>>4)&127)]^((s1>>>4)&32640))<<4);
    w=small[input+(s2&15)];
    s2=(w&15)|((compose[(w&~127)+((s2>>>4)&127)]^((s2>>>4)&32640))<<4);
    w=small[input+(s3&15)];
    s3=(w&15)|((compose[(w&~127)+((s3>>>4)&127)]^((s3>>>4)&32640))<<4);
    w=small[input+(s4&15)];
    s4=(w&15)|((compose[(w&~127)+((s4>>>4)&127)]^((s4>>>4)&32640))<<4);
  }
  return [a,b,c,s0,s1,s2,s3,s4];
}
function snapshot(env,state,t,requested){
  const [a,b]=env.low.get(t/8%env.flow.length);
  const lower=BigInt(a)|(BigInt(b)<<32n)|(BigInt(state[0])<<64n)|
    (BigInt(state[1])<<72n)|(BigInt(state[2])<<80n);
  return {requested,aligned:t,lower:lower.toString(16),group:state.slice(3)};
}
function applySnapshot(snapshot,suffix) {
  const i=lowStarts.indexOf(suffix&15);
  if(i<0)throw Error('unknown four-bit starting state');
  const packed=snapshot.group[i];
  const high=(packed&15)|(codePerm(packed>>>4,suffix>>>4)<<4);
  let x=BigInt('0x'+snapshot.lower)|(BigInt(high)<<84n);
  for(let t=snapshot.aligned;t<snapshot.requested;t++)x^=(x<<1n)|(x<<2n);
  return x&((1n<<92n)-1n);
}
function oddPasses(x,limit) {
  for(let i=0;i<limit;i++){if((x>>BigInt(2*i+1))&1n)return false;x^=(x<<1n)|(x<<2n);}
  return true;
}
function analyze(snapshots) {
  const map=new Map(snapshots.map(s=>[s.requested,s])),full=map.get(period);
  if(full.lower!=='1')throw Error('lower 84 bits do not return');
  const states=[0];
  for(let i=0;i<16;i++)states.push(Number(applySnapshot(full,states.at(-1))>>84n));
  if(states[16]!==0)throw Error('92-bit orbit failed to close');
  function physical(t) {
    const n=Math.floor(t/period),s=t%period;
    return applySnapshot(map.get(s),states[n]);
  }
  const result=[];
  for(let r=37;r<=40;r++){
    const P=2**r,at=physical(P),first=(()=>{for(let j=0;j<92;j++)if(((at^1n)>>BigInt(j))&1n)return j;return null;})();
    const tests=first===null?46:Math.floor(first/2);
    const residues=[];
    for(let base=0;base<P;base+=priorPeriod)for(const old of priorPhases){
      const t=base+old;
      if(t<P&&oddPasses(physical(t),tests))residues.push(t);
    }
    residues.sort((a,b)=>a-b);
    if(r===37&&JSON.stringify(residues)!==JSON.stringify(priorPhases))throw Error('rank-37 mismatch');
    result.push({rank:r,firstDifferingWithin92:first,oddTests:tests,residues});
  }
  return {period,statesAtMultiplesOfPeriod:states,results:result};
}
function replay() {
  const seq=targets(),env=environment(seq),snaps=[];
  let t=0,state=initial();
  for(const requested of seq){
    const aligned=requested-requested%8;
    state=walk(env,state,t,aligned);t=aligned;
    snaps.push(snapshot(env,state,t,requested));
  }
  return {snapshots:snaps,analysis:analyze(snaps)};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(replay(),null,2));
