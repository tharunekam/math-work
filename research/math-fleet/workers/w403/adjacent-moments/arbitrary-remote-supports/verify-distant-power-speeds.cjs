'use strict';
const {hybridBonus,qphases}=require('./verify-fifth-speed.cjs');
const {products,fixed}=require('./verify-one-sided-powers.cjs');
const catalog=require('./five-wide-check.json');
function replay(select=()=>true,onRow=()=>{}) {
 const H=49,K=1n<<BigInt(H),sq=K*K,layer=products(2*H,H);let f=1n;
 for(let i=0;i<H;i++)f=(f*layer[H+i])%sq;
 const base=[true,false].map(ord=>fixed(H,ord,H,f,H));
 const cases=[...catalog.zeroFixedPrefix,...catalog.newWide.filter(x=>x.D>76)],ledger=[];
 for(const row of cases){
  const v=row.v;if(!select(v))continue;
  const degree=Math.min(76,row.D),ph=qphases(v),phases=[];
  for(let side=0;side<2;side++)for(const p of ph){
   const initial=hybridBonus(v,degree,p,1400,18,true,base[side]);
   const traces=initial.closed?[initial]:[];
   if(!initial.closed)for(let seed=1;seed<2**v.length;seed++){
    let branch=hybridBonus(v,76,p,4600,20,true,base[side],null,seed);
    if(!branch.closed)branch=hybridBonus(v,76,p,13000,24,true,base[side],null,seed);
    traces.push(branch);
   }
   const closed=traces.every(x=>x.closed),states=traces.reduce((s,x)=>s+x.ledger.reduce((a,r)=>a+r[1],0),0);
   if(!closed)throw Error("open power spectrum "+[v,side,p].join("/"));
   phases.push({side,p,degree:initial.closed?degree:76,seeds:traces.length,closed,states,
      bits:2*Math.max(...traces.map(x=>x.ledger.length))+1});
  }
  const result={v,phases};ledger.push(result);onRow(result);
 }
 return ledger;
}
module.exports={replay};
if(require.main===module){
 const only=process.argv.find(x=>/^[0-9,]+$/.test(x));console.log(JSON.stringify(replay(v=>!only||v.join()===only),null,2));
}
