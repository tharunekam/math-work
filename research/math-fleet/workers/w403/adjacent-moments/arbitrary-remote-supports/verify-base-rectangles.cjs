'use strict';
const assert=require('node:assert/strict');
const {replayLargePair}=require('../leading-term/large_order_prefix.cjs');
const {enumerate}=require('./verify-recession-cardinality.cjs');

function primaryBaseScan(start,stop,state,n,H=65,saveCases=false){
  const bits=160n,scale=1n<<bits,Q=BigInt(n+2);let f=1n;for(let j=2n;j<=Q;j++)f*=j;f/=2n;const ref=f*scale, lead=1n<<BigInt(f.toString(2).length-1);
  let lo=state?BigInt(state[0]):scale,hi=state?BigInt(state[1]):scale;
  const out={eligible:0,candidates:0,closed:0,nodes:0,maxWidth:0,last:0,remaining:[],rows:[]};
  for(let m=start;m<=stop;m++){
    let a=lo*BigInt(m),b=hi*BigInt(m);const sh=BigInt(a.toString(2).length)-bits-1n;
    lo=a>>sh;hi=(b+(1n<<sh)-1n)>>sh;
    if(m<1995 || m%6!==2)continue;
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


function independentBaseScan(start, stop, prior, n, H=44) {
  const Q=BigInt(n+2), unit=1n<<BigInt(Math.max(192,8*H)), SCALE=1n<<192n, modMask=(1n<<BigInt(H+2))-1n;
  let qfact=1n;for(let j=2n;j<=Q;j++)qfact*=j;qfact/=2n;
  const lead=1n<<BigInt(qfact.toString(2).length-1);
  if(1995*1996/2<=n*H+qfact.toString(2).length+1)throw Error("distant mark bound");
  let A=prior?BigInt(prior[0]):SCALE, B=prior?BigInt(prior[1]):SCALE;
  const target=qfact*SCALE, roots=new Map();
  let orders=0, visited=0, tests=0, nodesBuilt=0, maxDepth=0, maxR=0;
  function ceil(a,b){return (a+b-1n)/b;}
  function lowMoment(d,list){
    const E=[1n];
    for(const e of list){
      E.push(0n);
      for(let j=E.length-1;j>0;--j)E[j]=(E[j]+(E[j-1]<<BigInt(e)))&modMask;
    }
    let z=1n,num=1n;
    for(let j=1;j<E.length;j++){num=num*BigInt(d+j-1)&modMask;z=(z+num*E[j])&modMask;}
    return z;
  }
  function recipE(list){
    const E=[unit,0n,0n,0n,0n,0n,0n,0n,0n];
    for(const e of list)for(let j=8;j>0;j--)E[j]+=E[j-1]>>BigInt(e);
    return E;
  }
  function enclosure(order,count,rec,h,isOrd){
    let partial=unit, fall=1n;
    for(let j=1;j<=Math.min(8,count);j++){
      fall*=order-BigInt(j-1);partial+=rec[j]/fall;
    }
    // Eight directed quotient remainders and the ordinary tail from degree nine.
    let upper=partial+8n;
    if(isOrd)upper+=ceil(unit,order**8n*(order-1n));
    const den=(order-BigInt(count))<<BigInt(h);
    return [partial,ceil(upper*den,den-1n)];
  }
  function exactT(list,h) {
    const E=[1n];
    for(const e of list){E.push(0n);const w=1n<<BigInt(H-e);for(let j=E.length-1;j>0;j--)E[j]+=w*E[j-1];}
    let a=unit, f=1n;
    for(let j=1;j<E.length;j++){f*=Q-BigInt(j-1);a+=(unit*E[j])/(f<<BigInt(H*j));}
    const dd=(Q-BigInt(list.length))<<BigInt(h);
    return [a,ceil((a+BigInt(list.length))*dd,dd-1n)];
  }
  function node(h,S,T){
    nodesBuilt++;
    return {h,S,T,SR:recipE(S),boundsT:exactT(T,h),children:null};
  }
  function branch(v) {
    if(v.children) return v.children;
    const e=v.h+1;
    const b=Number(((lowMoment(3,v.T)-lowMoment(1,v.S))>>BigInt(e))&1n);
    const cs=[];
    for(let takeT=0;takeT<=1;takeT++){
      // Its last exceptional mark exceeds H by the factorial and sum-of-exponents comparison above.
      if(takeT && v.T.length===n-1)continue;
      cs.push(node(e,(takeT^b)?[...v.S,e]:v.S,takeT?[...v.T,e]:v.T));
    }
    v.children=cs;return cs;
  }
  const unresolved=[];
  for(let m=start;m<=stop;m++) {
    // This independent factorial normalization uses 192 fractional bits.
    const x=A*BigInt(m),y=B*BigInt(m),shift=BigInt(x.toString(2).length-193);
    const div=1n<<shift;A=x/div;B=ceil(y,div);
    if(A<SCALE||B>2n*SCALE+SCALE/1000n)throw Error('factorial mantissa');
    if(m<1995 || m%6!==2)continue;
    orders++;for(const power of [lead,2n*lead]){const down=power*A,up=power*B;
    if(up<=target||(Q-1n)*down>Q*target)continue;
    if(down<=target)throw Error('unresolved factorial ratio');
    for(let R=1; ;R++) {
      const M=1n<<BigInt(R), q=Q*M, p=BigInt(m)*M;
      // The exceptional total is at most q/(q-2) and ordinary total >=1.
      if(down*(q-2n)>target*q)break;
      if(R>H)throw Error('raise the independent prefix depth');
      // Lower ratio follows the required minimum reciprocal on T and rS<2/M.
      if(up*q*p<target*(q+1n)*(p-2n))continue;
      maxR=Math.max(maxR,R);tests++;
      if(!roots.has(R))roots.set(R,node(R,[R],[R]));
      const pending=[roots.get(R)];
      while(pending.length){
        const v=pending.pop();visited++;maxDepth=Math.max(maxDepth,v.h);
        const [slo,shi]=enclosure(BigInt(m),v.S.length,v.SR,v.h,true);
        const [tlo,thi]=v.boundsT;
        if(down*slo>target*thi||up*shi<target*tlo)continue;
        if(v.h===H){unresolved.push([m,R]);break;}
        pending.push(...branch(v));
      }
    }
  }
  }
  return {start,end:stop,n,H,orders,tests,visited,nodesBuilt,maxDepth,maxR,unresolved,state:[String(A),String(B)]};
}

function verify() {
  const {baseLimits}=enumerate(), result={};
  for (const [key,limit] of Object.entries(baseLimits)) {
    const b=Number(key);
    const primary=primaryBaseScan(1,limit,null,b,65);
    const independent=independentBaseScan(1,limit,null,b,70);
    delete primary.rows;
    assert.equal(primary.remaining.length,0);
    assert.equal(independent.unresolved.length,0);
    result[b]={to:limit,primary,independent};
  }
  assert.deepEqual(result,require('./base-rectangle-check.json'));
  return Object.keys(result).length;
}
module.exports={primaryBaseScan,independentBaseScan,verify};
if (require.main===module) console.log('Verified '+verify()+' complete base rectangles');
