'use strict';
const {halfRows,columns,fixedTrie}=require('./enumerate.cjs');
const {population}=require('./opposite.cjs');
function countLeft() {
  const totals={}, parity=0x555555;
  if(halfRows(22,14).length||halfRows(23,15).length)throw Error("half capacity");
  for(const L of [2,3])for(let a=20;a<=24;a++)for(let e=a-13;e<=14;e++)totals[[L,a,e]]=0;
  const leftBins=new Map();
  for(let k=6;k<=13;k++) {
    const hist=halfRows(22,k);
    for(const L of [2,3]) leftBins.set([L,k].join(),hist.filter(x=>(x&31)===(31^(1<<L))));
  }
  // The independent split uses the contiguous intervals 0 through 21 and 22 through 44.
  for(let j=7;j<=14;j++) {
    const right=halfRows(23,j);
    if(!right.length)continue;
    const digit=new Uint8Array(right.length);
    for(let i=0;i<right.length;i++)digit[i]=population(right[i]&parity);
    const planes=columns(right,23), initial=(1n<<BigInt(right.length))-1n, bad=new Map();
    for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++) {
      if(a>=22||a+3*d<22)continue;
      let req=0, hit=initial;
      for(let s=a;s<=a+3*d;s+=d){if(s<22)req|=1<<s;else hit&=planes[s-22];}
      bad.set(req,(bad.get(req)||0n)|hit);
    }
    const guards=[...bad.entries()];
    for(const L of [2,3])for(let size=20;size<=27;size++){
      const slots=size-j, candidates=leftBins.get([L,slots].join());
      if(!candidates?.length)continue;
      const counts=Array(25).fill(0);
      function visit(t,prev,live){
        const w=t.word;
        for(const [q,block] of guards)if((w&q)===q&&(prev&q)!==q){live&=~block;if(!live)return;}
        if(t.a){visit(t.a,w,live);visit(t.b,w,live);return;}
        const e=population(w&parity),hex=live.toString(16);
        for(let i=hex.length,off=0;i>0;i-=8,off+=32){
          let u=parseInt(hex.slice(Math.max(0,i-8),i),16)>>>0;
          while(u){const p=31-Math.clz32(u&-u);counts[e+digit[off+p]]++;u=(u&(u-1))>>>0;}
        }
      }
      visit(fixedTrie(candidates),0,initial);
      for(let e=0;e<=24;e++)if(counts[e]){
        const key=[L,size,e].join();
        if(!(key in totals))throw Error('uncovered parity '+key);
        totals[key]+=counts[e];
      }
    }
  }
  return totals;
}
module.exports={countLeft};
if(require.main===module)console.log(JSON.stringify(countLeft()));
