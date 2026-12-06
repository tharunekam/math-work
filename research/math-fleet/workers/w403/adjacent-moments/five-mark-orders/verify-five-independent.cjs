'use strict';

function independentFive(start, stop, prior) {
  const Q=7n, H=44, unit=1n<<192n, SCALE=1n<<192n, modMask=(1n<<BigInt(H+2))-1n;
  let A=prior?BigInt(prior[0]):SCALE, B=prior?BigInt(prior[1]):SCALE;
  const target=2520n*SCALE, roots=new Map();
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
    const E=[unit,0n,0n,0n,0n];
    for(const e of list)for(let j=4;j>0;j--)E[j]+=E[j-1]>>BigInt(e);
    return E;
  }
  function enclosure(order,count,rec,h,isOrd){
    let partial=unit, fall=1n;
    for(let j=1;j<=Math.min(4,count);j++){
      fall*=order-BigInt(j-1);partial+=rec[j]/fall;
    }
    // Four directed quotient remainders and, on the ordinary side, all degrees >=5.
    let upper=partial+4n;
    if(isOrd)upper+=ceil(unit,order**4n*(order-1n));
    const den=(order-BigInt(count))<<BigInt(h);
    return [partial,ceil(upper*den,den-1n)];
  }
  function node(h,S,T){
    nodesBuilt++;
    return {h,S,T,SR:recipE(S),boundsT:enclosure(Q,T.length,recipE(T),h,false),children:null};
  }
  function branch(v) {
    if(v.children) return v.children;
    const e=v.h+1;
    const b=Number(((lowMoment(3,v.T)-lowMoment(1,v.S))>>BigInt(e))&1n);
    const cs=[];
    for(let takeT=0;takeT<=1;takeT++){
      // The fifth T mark must exceed H since m>2001 and W1(S)>=2^(m(m+1)/2).
      if(takeT && v.T.length===4)continue;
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
    if(m<=2001 || m%2===0 || m%3===1)continue;
    orders++;const down=2048n*A,up=2048n*B;
    if(up<=target||6n*down>7n*target)continue;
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
  return {start,end:stop,orders,tests,visited,nodesBuilt,maxDepth,maxR,unresolved,state:[String(A),String(B)]};
}
function verify(){
  const assert=require('node:assert/strict'),receipt=require('./five-mark-check.json');
  let state=null,next=1;
  for(const expected of receipt.independent_batches){
    assert.equal(expected.start,next);
    const got=independentFive(next,expected.end,state);
    assert.deepEqual(got,expected);assert.equal(got.unresolved.length,0);
    state=got.state;next=expected.end+1;
  }
  assert.equal(next,receipt.ordinary_last+1);
  return receipt.independent;
}
module.exports={independentFive,verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
