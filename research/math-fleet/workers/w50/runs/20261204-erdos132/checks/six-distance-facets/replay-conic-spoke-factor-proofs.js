'use strict';
function replay(packet){
  const P=packet.pool.map(p=>p.map(BigInt)),at=i=>{if(!Number.isInteger(i)||i<0||i>=P.length)throw Error('bad polynomial id');return P[i]};
  const eq=(a,b)=>{const n=Math.max(a.length,b.length);for(let i=0;i<n;i++)if((a[i]||0n)!==(b[i]||0n))throw Error('integer coefficient mismatch')};
  const plus=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n));
  const times=(a,b)=>{const r=[];for(let j=0;j<b.length;j++)for(let i=0;i<a.length;i++)r[i+j]=(r[i+j]||0n)+a[i]*b[j];return r};
  let removed=0,retained=0;
  for(const v of packet.simplifications){
    const scalar=BigInt(v.scale);if(!scalar)throw Error('zero scale');let prod=[scalar];
    for(const [factor,select,quotient] of v.removals){
      if(!Number.isInteger(select)||select<0||select>=packet.badIds.length)throw Error('bad physical blocker id');
      eq(at(packet.badIds[select]),times(at(factor),at(quotient)));prod=times(prod,at(factor));removed++;
    }
    for(const [factor,quotient] of v.radical){eq(at(v.out),times(at(factor),at(quotient)));prod=times(prod,at(factor));retained++;}
    eq(at(v.raw),prod);
  }
  for(const b of packet.bezouts){
    if(!BigInt(b.scale))throw Error('zero Bezout scale');
    eq(plus(times(at(b.u),at(b.a)),times(at(b.v),at(b.b))),times([BigInt(b.scale)],at(b.out)));
  }
  return {idx:packet.idx,removed,retained,identities:packet.simplifications.length+packet.bezouts.length+removed+retained};
}
module.exports=replay;
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
    families=read('seven-five-family-conics.json'),charts=read('seven-five-conic-stars.json'),{generate}=require('./certify-conic-spoke-elimination.js');
  const all=families.map(f=>replay(generate(f,charts.find(c=>c.idx===f.idx))));
  console.log(JSON.stringify(all));
}
