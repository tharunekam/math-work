'use strict';
function asBits(n){return Array.from({length:100},(_,i)=>Number(n>>BigInt(i)&1n));}
function asInteger(bits){return bits.reduceRight((x,b)=>(x<<1n)+BigInt(b),0n);}
function tick(a){return a.map((x,i)=>x^((a[i-1]||0)|(a[i-2]||0)));}
function decode(q,label,hi){
  const lane=q.lanes[label];
  const out=asBits(BigInt('0x'+q.lower));
  for(let j=0;j<12;j++)out[84+j]=Math.floor(lane/2**j)%2;
  const coeff=Math.floor(lane/4096);
  for(let j=0;j<4;j++){
    const word=2**j-1+hi%2**j;
    out[96+j]=(Math.floor(hi/2**j)%2)^(Math.floor(coeff/2**word)%2);
  }
  let a=out;
  for(let k=q.aligned;k<q.requested;k++)a=tick(a);
  return a;
}
function verify(all,old,extra){
  if(all.length!==16)throw Error('sixteen disjoint time intervals required');
  const T=2**36,P=2**41;
  const ranked=[...new Set(old.results[0].residues.flatMap(m=>[m,m+2**40]))].sort((a,b)=>a-b);
  let state=1n,joins=0;
  const states=[0],rows=[];
  for(let k=0;k<32;k++){
    const origin=Number((state>>84n)&4095n),wanted=ranked.filter(t=>k*T<=t&&t<(k+1)*T);
    const samples=new Map();
    for(let j=0;j<16;j++){
      const seg=all[j],idx=seg.starts.indexOf(origin),inputHigh=Number(state>>96n);
      if(seg.index!==j||seg.lo!==j*2**32||seg.hi!==(j+1)*2**32||idx<0||seg.starts.length!==32)throw Error('coverage or source index');
      const first=seg.samples[0],last=seg.samples.at(-1);
      if(first.requested!==seg.lo||last.requested!==seg.hi||asInteger(decode(first,idx,inputHigh))!==state)throw Error('physical joining state');
      joins++;
      for(const q of seg.samples){
        if(wanted.includes(k*T+q.requested))samples.set(k*T+q.requested,asInteger(decode(q,idx,inputHigh)));
      }
      state=asInteger(decode(last,idx,inputHigh));
    }
    states.push(Number(state>>84n));
    for(const t of wanted){
      if(!samples.has(t))throw Error('missing candidate');
      let v=asBits(samples.get(t)),i=0;
      for(;i<50;i++){if(v[2*i+1])break;v=tick(v);}
      rows.push({half_size:t,state:samples.get(t).toString(16),first_failure_in_100:i===50?null:i});
    }
  }
  if(state!==1n)throw Error('100-bit physical period did not close');
  const survive=rows.filter(o=>o.first_failure_in_100===null).map(o=>o.half_size);
  if(survive.some(x=>!old.results[1].residues.includes(x)))throw Error('contradicts the 96-bit prefix');
  const later=survive.filter(m=>m>4&&m!==extra.time).at(0)??P;
  const upper=2*later-1;
  return {period:P,base:T,joins,states,rows,survive,upper,remaining_count:survive.length,
    upper_Banach_numerator:survive.length,upper_Banach_denominator:2**49,
    H2_boundary_through_multiplier:Math.floor((2**49-1)/survive.length)};
}
if(typeof module!=='undefined')module.exports={verify};
