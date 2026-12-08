'use strict';
const T=2**36, oldPeriod=2**37, starts=[0,9,12,5,13];
function truthMaps(snap){
  return snap.group.map(tuple=>{
    const low=tuple%16,coef=Math.floor(tuple/16);
    return Array.from({length:16},(_,x)=>{
      const y=Array.from({length:4},(_,j)=>{
        const prefix=x%2**j,entry=2**j-1+prefix;
        return (Math.floor(x/2**j)%2)^(Math.floor(coef/2**entry)%2);
      });
      return low+16*y.reduce((v,b,j)=>v+b*2**j,0);
    });
  });
}
function physical(snap,input){
  const lane=starts.indexOf(input%16);
  if(lane<0)throw Error('missing input suffix '+input);
  const upper=truthMaps(snap)[lane][Math.floor(input/16)];
  // Independent scalar front rule, including the low sites at the later tick.
  let value=BigInt('0x'+snap.lower)+(BigInt(upper)<<84n);
  let row=Array.from({length:92},(_,i)=>Number(value>>BigInt(i)&1n));
  for(let k=snap.aligned;k<snap.requested;k++)row=row.map((x,i)=>x^((row[i-1]||0)|(row[i-2]||0)));
  return row;
}
function fromHex(s){return Array.from({length:Math.ceil(4*s.length)},(_,i)=>Number(BigInt('0x'+s)>>BigInt(i)&1n));}
function pass(row,limit){
  for(let i=0;i<limit;i++) {
    if(row[2*i+1])return false;
    row=row.map((x,j)=>x^((row[j-1]||0)|(row[j-2]||0)));
  }
  return true;
}
function verify(cp,old,wide) {
  const snapshots=new Map(cp.snapshots.map(s=>[s.requested,s]));
  const initial=snapshots.get(0);
  if(initial.lower!=='1')throw Error('initial physical state');
  for(let i=0;i<starts.length;i++)for(let high=0;high<16;high++)
    if(truthMaps(initial)[i][high]!==starts[i]+16*high)throw Error('nonidentity initial map');
  const terminal=snapshots.get(T);
  if(!terminal||terminal.lower!=='1')throw Error('unclosed 84-site driver');
  const nibble=truthMaps(terminal),suffix=[0];
  for(let j=0;j<16;j++) {
    const c=suffix[j],i=starts.indexOf(c%16);
    if(i<0)throw Error('unknown low nibble at period '+j);
    suffix.push(nibble[i][Math.floor(c/16)]);
  }
  if(suffix[16]!==0)throw Error('nonclosing whole orbit');
  function state(m){
    const s=snapshots.get(m%T);
    if(!s)throw Error('unrecorded offset');
    return physical(s,suffix[Math.floor(m/T)%16]);
  }
  let oldMatches=0,wideMatches=0;
  for(const [list,width,key] of [[old.samples,88,'frontHex'],[wide.samples,92,'state']]){
    for(const x of list){
      if(!snapshots.has(x.time%T))continue;
      const bits=fromHex(x[key]),row=state(x.time);
      for(let j=0;j<width;j++)if(row[j]!== (bits[j]||0))throw Error('independent source mismatch '+x.time+' bit '+j);
      if(width===88)oldMatches++;else wideMatches++;
    }
  }
  const prior=old.results.find(c=>c.rank===37).residues;
  const result=[];
  for(let r=37;r<=40;r++){
    const P=2**r;
    const at=state(P),j=at.findIndex((b,i)=>b!==Number(i===0)),count=j<0?46:Math.floor(j/2),residues=[];
    for(let k=0;k<P;k+=oldPeriod)for(const m of prior){
      const n=m+k;
      if(n<P&&pass(state(n),count))residues.push(n);
    }
    residues.sort((a,b)=>a-b);
    result.push({rank:r,firstDifferingWithin92:j<0?null:j,oddTests:count,residues});
  }
  if(JSON.stringify(result)!==JSON.stringify(cp.analysis.results)||JSON.stringify(suffix)!==JSON.stringify(cp.analysis.statesAtMultiplesOfPeriod))throw Error('rank receipts differ');
  return {physical_bit_width:92,base_period:T,represented_endpoint:16*T,
    direct_88_bit_samples_matched:oldMatches,direct_92_bit_samples_matched:wideMatches,
    states_at_base_periods:suffix,results:result};
}
if(typeof module!=='undefined'&&require.main===module){
 const fs=require('node:fs'),read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
 console.log(JSON.stringify(verify(...process.argv.slice(2,5).map(read)),null,2));
}
