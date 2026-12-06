"use strict";

function replayLinearWindows(p,q,R,heads,maxHeight,guardBits=24,extraBits=115) {
  // p is the ordinary terminal order. The exceptional cardinality is q-2.
  // Both normalized factorial heads use the dyadic scaling checked by the caller.
  function check(x,msg){if(!x)throw Error(msg);}
  function upShift(x,shift){return -((-x)>>BigInt(shift));}
  function ceilDiv(x,y){return (x+y-1n)/y;}
  // Directed reciprocal coefficients and exact low residues have different cutoffs.
  function windowParameters(order,capacity,d,end) {
    const precision=end+extraBits;
    const [lo,hi]=heads[order].map(BigInt);
    const drop=lo.toString(2).length-1-precision;
    check(drop>=2,"insufficient factorial head");
    const head=lo>>BigInt(drop);
    check(upShift(hi,drop)-head<=2n,"uncertain factorial enclosure");
    const mask=(1n<<BigInt(end+1))-1n;
    const decay=R+BigInt(order).toString(2).length-2;
    check(decay>0,"nonpositive reciprocal decay");
    const jMax=Math.min(capacity,Math.ceil((precision+4)/decay));
    const error=BigInt(3*(end+1)*(jMax+1)+16);
    const coefficients=[1n],increment=[BigInt(d)];
    let degree=0;
    while((degree+1)*R+(degree+1)*degree/2<end+1) {
      degree++;
      coefficients.push(coefficients.at(-1)*BigInt(d+degree-1)&mask);
      increment.push(increment.at(-1)*BigInt(d+degree)&mask);
    }
    return {order,capacity,d,head,mask,jMax,error,coefficients,increment};
  }
  // Descending exponents keep most truncated coefficient lists short.
  function anchor(bits,parameters,h,end) {
    const {order,capacity,head,mask,jMax,error,coefficients,increment}=parameters;
    const positive=[1n],reciprocal=[head], digits=bits.toString(2);
    let count=0;
    for(let i=0;i<digits.length;i++)if(digits[i]==="1") {
      const exp=BigInt(digits.length-1-i);
      count++;
      for(let j=Math.min(positive.length,coefficients.length-1);j>0;j--) {
        const change=positive[j-1]<<exp&mask;
        positive[j]=((positive[j]||0n)+change)&mask;
      }
      while(positive.length>1 && positive.at(-1)===0n)positive.pop();
      for(let j=Math.min(reciprocal.length,jMax);j>0;j--) {
        const change=(reciprocal[j-1]>>exp)/BigInt(order-j+1);
        reciprocal[j]=(reciprocal[j]||0n)+change;
      }
      while(reciprocal.length>1 && reciprocal.at(-1)===0n)reciprocal.pop();
    }
    let base=0n, slopeLo=0n,slopeHi=error,low=0n,co=0n;
    for(let j=0;j<reciprocal.length;j++) {
      const v=reciprocal[j],den=BigInt(order-j);
      base+=v;
      if(count<capacity){slopeLo+=v/den;slopeHi+=ceilDiv(v,den);}
    }
    for(let j=0;j<positive.length;j++){
      low=(low+positive[j]*coefficients[j])&mask;
      co=(co+positive[j]*increment[j])&mask;
    }
    if(count===capacity)slopeHi=0n;
    const future=1n<<BigInt(h);
    const nonlinear=ceilDiv(slopeHi,future*(future-1n));
    return {base,upper:base+error,slopeLo,slopeHi,nonlinear,count,low,
      increment:co&((1n<<BigInt(end-h))-1n)};
  }
  let frontier=[[1n<<BigInt(R),1n<<BigInt(R)]], stages=[], totalNodes=0,maxWidth=1;
  for(let h=R;h<maxHeight && frontier.length;) {
    const end=Math.min(maxHeight,2*h+1,h+Math.max(4,h-guardBits));
    check(end<=2*h+1,"quadratic 2-adic term may survive");
    const Sparam=windowParameters(p,p,1,end),Tparam=windowParameters(q,q-2,3,end);
    const result=[],widthAt=Array(end-h+1).fill(0),mask=(1n<<BigInt(end-h))-1n;
    let nodes=0;
    for(const [sx,ty] of frontier){
      const S=anchor(sx,Sparam,h,end),T=anchor(ty,Tparam,h,end);
      check(((T.low-S.low)&((1n<<BigInt(h+1))-1n))===0n,"initial low digits");
      const carry=(T.low-S.low)>>BigInt(h+1)&mask;
      // Each branch stores the affine 2-adic carry, its two real bounds,
      // the next bits already chosen, and both occupied-position counts.
      let branches=[{c:carry,lo:S.base-T.upper-T.nonlinear,hi:S.upper-T.base+S.nonlinear,
        s:0n,t:0n,sc:S.count,tc:T.count}];
      for(let at=h;at<=end && branches.length;at++) {
        widthAt[at-h]+=branches.length;
        nodes+=branches.length;
        const next=[], exp=at+1, bit=1n<<BigInt(at-h);
        const stail=upShift(S.slopeHi,at),ttail=upShift(T.slopeHi,at);
        const stepSlo=S.slopeLo>>BigInt(exp),stepShi=upShift(S.slopeHi,exp);
        const stepTlo=T.slopeLo>>BigInt(exp),stepThi=upShift(T.slopeHi,exp);
        for(const b of branches) {
          if(b.lo>(b.tc<q-2?ttail:0n) || b.hi< -(b.sc<p?stail:0n))continue;
          if(at===end) {result.push([sx|(b.s<<BigInt(h+1)),ty|(b.t<<BigInt(h+1))]);continue;}
          const mismatch=Number(b.c&1n);
          for(let t=0;t<2;t++) {
            const s=t^mismatch;
            if(b.sc+s>p||b.tc+t>q-2)continue;
            const residue=b.c+(t?T.increment:0n)-(s?S.increment:0n);
            check((residue&1n)===0n,"carry parity");
            next.push({c:residue>>1n,lo:b.lo+(s?stepSlo:0n)-(t?stepThi:0n),
              hi:b.hi+(s?stepShi:0n)-(t?stepTlo:0n),s:s?b.s|bit:b.s,t:t?b.t|bit:b.t,sc:b.sc+s,tc:b.tc+t});
          }
        }
        branches=next;
      }
    }
    const peak=widthAt.reduce((a,x)=>Math.max(a,x),0), last=h+widthAt.findLastIndex(x=>x>0);
    maxWidth=Math.max(peak,maxWidth);totalNodes+=nodes;
    stages.push({start:h,end,parents:frontier.length,nodes,peak,last,remaining:result.length});
    frontier=result;h=end;
  }
  return {ordinary:p,exceptional:q-2,R,maxHeight,guardBits,extraBits,nodes:totalNodes,
    peak:maxWidth,remaining:frontier.length,stages};
}

module.exports={replayLinearWindows};
