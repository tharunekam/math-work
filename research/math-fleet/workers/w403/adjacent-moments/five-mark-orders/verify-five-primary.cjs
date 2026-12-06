'use strict';

const assert=require('node:assert/strict');
const {replayLargePair}=require('../leading-term/large_order_prefix.cjs');
const receipt=require('./five-mark-check.json');

function scanLo(start,stop,state,saveCases=false){
  const bits=160n,scale=1n<<bits,ref=2520n*scale;
  let lo=state?BigInt(state[0]):scale,hi=state?BigInt(state[1]):scale;
  const out={eligible:0,candidates:0,closed:0,nodes:0,maxWidth:0,last:0,remaining:[],rows:[]};
  for(let m=start;m<=stop;m++){
    let a=lo*BigInt(m),b=hi*BigInt(m);const sh=BigInt(a.toString(2).length)-bits-1n;
    lo=a>>sh;hi=(b+(1n<<sh)-1n)>>sh;
    if(lo<scale||hi>2n*scale+scale/1000n)throw Error('factorial mantissa');
    if(m<=2001||!(m%2)||m%3===1)continue;
    out.eligible++;const low=lo<<11n,up=hi<<11n;
    if(up*2000n<ref*1999n||low*6n>ref*7n)continue;
    const heads={[m]:[low,up],7:[ref,ref]};
    for(let R=1;R<=13;R++){
      const M=1n<<BigInt(R),p=BigInt(m)*M,q=7n*M;
      if(up*q*p<ref*(q+1n)*(p-2n)||low*(q-2n)*(p+1n)>ref*q*p)continue;
      out.candidates++;
      const row=replayLargePair(m,7,R,heads,42);out.nodes+=row.nodes;out.maxWidth=Math.max(out.maxWidth,row.maxWidth);out.last=Math.max(out.last,row.stages.at(-1)[0]);
      if(row.remaining)out.remaining.push([m,R,String(lo),String(hi),row.remaining,row.maxWidth]);
      else out.closed++;
      if(saveCases)out.rows.push([m,R,row.nodes,row.stages.at(-1)[0],row.maxWidth,row.remaining]);
    }
  }
  out.state=[String(lo),String(hi)];return out;
}

function verify(){
  let state=null,next=1;
  for(const expected of receipt.primary_batches){
    assert.equal(expected.start,next);
    const got=scanLo(next,expected.end,state);delete got.rows;
    assert.deepEqual({...got,start:next,end:expected.end},expected);
    assert.equal(got.remaining.length,0);
    state=got.state;next=expected.end+1;
  }
  assert.equal(next,receipt.ordinary_last+1);
  return receipt.primary;
}
module.exports={scanLo,verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
