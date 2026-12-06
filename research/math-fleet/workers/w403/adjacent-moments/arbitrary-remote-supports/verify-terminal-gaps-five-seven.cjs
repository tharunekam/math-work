'use strict';
const {hybridBonus,qphases}=require('./verify-fifth-speed.cjs');
const {fixedPrefixes}=require('./verify-terminal-growth.cjs');
const earlier=require('./five-wide-check.json');
const unresolved=new Set(['1,2,3,4,5','1,2,3,4,6']);
const cappedKeys=new Set(['1,2,3,5,6','1,2,3,5,7','1,2,3,5,8']);
function replay(select = () => true, onRow = () => {}) {
  const bases=new Map(),all=[];
  const cases=[...earlier.zeroFixedPrefix,...earlier.newWide.filter(row=>row.D>76)];
  for(const row of cases){
    const v=row.v,key=v.join(),bounded=cappedKeys.has(key);
    if(!select(v)||unresolved.has(key))continue;
    const H=bounded?47:41,end=H+2,D=bounded?76:Math.min(76,row.D);
    const zero=row.D<=D?row:earlier.degree76.find(r=>r.v.join()===key);
    if(!zero||zero.D>D)throw Error('missing earlier certificate');
    const phases=qphases(v),known=phases.map(p=>{
      const tr=zero.phases.find(r=>r[0][0]===p[0]&&r[0][1]===p[1]);
      if(!tr)throw Error('missing zero phase');return [{mod:1n<<BigInt(2*tr[1]+1),C:0n,B:0n}];
    });
    let cached=0,calls=0,states=0,maxBits=0,prescribed=0,algebraic=0;
    for(const gap of [5,7])for(let A=4;A<=end;A++)for(const small of [true,false]){
      if(small&&A%2===0){algebraic++;continue;}
      prescribed++;
      const id=[gap,A,small,H].join('/');
      if(!bases.has(id))bases.set(id,fixedPrefixes(A,gap,small,H));
      const base=bases.get(id),[C,B]=base;
      // Once all truncated-word capacity bounds are exceeded their exact values have no effect.
      const K=2**Math.min(A,12),Q=K+gap;
      const raw=small?[[K-1,K/4-1],[Q-3,Q-3]]:[[Q-1,Q-1],[K-3,K/2-3]];
      const cap=bounded?raw.map(([n,p])=>[Math.min(n,125),Math.min(p,100)]):null;
      for(let i=0;i<phases.length;i++){
        if(known[i].some(r=>(C-r.C)%r.mod===0n&&(B-r.B)%r.mod===0n&&
            (!r.cap||cap.every(([n,p],s)=>n<=r.cap[s][0]&&p<=r.cap[s][1])))){cached++;continue;}
        const first=hybridBonus(v,D,phases[i],bounded?3600:4200,bounded?23:20,true,base,cap);
        if(!first.closed)throw Error('open '+[key,id,phases[i]].join(':'));
        const width=2*first.ledger.length+1;
        known[i].push({C,B,mod:1n<<BigInt(width),cap});
        calls++;maxBits=Math.max(maxBits,width);
        states+=first.ledger.reduce((n,r)=>n+r[1],0);
      }
    }
    if(calls+cached!==prescribed*phases.length)throw Error('coverage');
    const result={v,D,algebraic,prescribed,phases:phases.length,cached,calls,states,maxBits};
    all.push(result);onRow(result);
  }
  return all;
}
module.exports={replay};
if(require.main===module){
 const wanted=process.argv.find(x=>/^[0-9,]+$/.test(x));
 console.log(JSON.stringify(replay(v=>!wanted||v.join()===wanted),null,2));
}
