'use strict';
const assert=require('node:assert/strict');
const {replayLargePair}=require('../leading-term/large_order_prefix.cjs');
const receipt=require('./small-order-check.json');

function scanSmall(start,stop,state,n,H=52,saveCases=false){
  const bits=160n,scale=1n<<bits,Q=BigInt(n+2);let f=1n;for(let j=2n;j<=Q;j++)f*=j;f/=2n;const ref=f*scale, lead=1n<<BigInt(f.toString(2).length-1);
  let lo=state?BigInt(state[0]):scale,hi=state?BigInt(state[1]):scale;
  const out={eligible:0,candidates:0,closed:0,nodes:0,maxWidth:0,last:0,remaining:[],rows:[]};
  for(let m=start;m<=stop;m++){
    let a=lo*BigInt(m),b=hi*BigInt(m);const sh=BigInt(a.toString(2).length)-bits-1n;
    lo=a>>sh;hi=(b+(1n<<sh)-1n)>>sh;
    if(m<=2001||!(m%2)||m%3===1)continue;
    if(lo<scale||hi>2n*scale+scale/1000n)throw Error("factorial mantissa");
    out.eligible++;for(const power of [lead,2n*lead]){const low=lo*power,up=hi*power;
    if(up<=ref||low*(Q-1n)>ref*Q)continue;
    if(low<=ref)throw Error("factorial ratio straddles one");
    const heads={[m]:[low,up],[n+2]:[ref,ref]};
    for(let R=1; ;R++){
      if(R>H)throw Error("increase depth for exceptionally close factorials");
      const M=1n<<BigInt(R),p=BigInt(m)*M,q=Q*M;
      if(low*(q-2n)>ref*q)break;
      if(up*q*p<ref*(q+1n)*(p-2n)||low*(q-2n)*(p+1n)>ref*q*p)continue;
      out.candidates++;
      const row=replayLargePair(m,n+2,R,heads,H);out.nodes+=row.nodes;out.maxWidth=Math.max(out.maxWidth,row.maxWidth);out.last=Math.max(out.last,row.stages.at(-1)[0]);
      if(row.remaining)out.remaining.push([m,R,String(lo),String(hi),row.remaining,row.maxWidth]);
      else out.closed++;
      if(saveCases)out.rows.push([m,R,row.nodes,row.stages.at(-1)[0],row.maxWidth,row.remaining]);
    }
  }
  }
  out.state=[String(lo),String(hi)];return out;
}

function verify(){
  for(const n of receipt.exceptional_sizes){
    let state=null,next=1;
    for(const expected of receipt.orders[n].primary_batches){
      assert.equal(expected.start,next);
      const got=scanSmall(next,expected.end,state,n,52);delete got.rows;
      assert.deepEqual({...got,start:next,end:expected.end},expected);
      assert.equal(got.remaining.length,0);
      next=expected.end+1;state=got.state;
    }
    assert.equal(next,receipt.ordinary_last+1);
  }
  return receipt.summary;
}
module.exports={scanSmall,verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
