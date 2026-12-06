"use strict";

// All integer values representing factorials, dyadic anchor values, masks and
// complete block carries use BigInt. Small subblocks admit the 47-bit bound
// proved in WeightedSeparation16.md.
function replayWindowSegment(p, q, R, heads, maxHeight, guardBits, extraBits, start, frontier, adaptive) {
  function check(value, message) { if (!value) throw Error(message); }
  function upShift(x, shift) { return -((-x) >> BigInt(shift)); }
  function ceilDiv(x, y) { return (x+y-1n)/y; }
  function bounded(x) {
    const n=Number(x);
    check(Number.isSafeInteger(n), "invalid local integer");
    return n;
  }
  function windowParameters(order, capacity, d, end) {
    const precision=end+extraBits;
    const [lo,hi]=heads[order].map(BigInt);
    const drop=lo.toString(2).length-1-precision;
    check(drop>=2,"insufficient factorial head");
    const head=lo>>BigInt(drop);
    check(upShift(hi,drop)-head<=2n,"uncertain factorial head");
    const mask=(1n<<BigInt(end+1))-1n;
    const decay=R+BigInt(order).toString(2).length-2;
    check(decay>0,"nonpositive reciprocal decay");
    const jMax=Math.min(capacity,Math.ceil((precision+4)/decay));
    const error=BigInt(3*(end+1)*(jMax+1)+16);
    const coefficients=[1n], increment=[BigInt(d)];
    let degree=0;
    while((degree+1)*R+(degree+1)*degree/2<end+1) {
      degree++;
      coefficients.push((coefficients.at(-1)*BigInt(d+degree-1))&mask);
      increment.push((increment.at(-1)*BigInt(d+degree))&mask);
    }
    return {order,capacity,head,mask,jMax,error,coefficients,increment};
  }
  function anchor(bits, parameters, h, end) {
    const {order,capacity,head,mask,jMax,error,coefficients,increment}=parameters;
    const positive=[1n], reciprocal=[head], digits=bits.toString(2);
    let count=0;
    for(let i=0;i<digits.length;i++) if(digits[i]==="1") {
      const exponent=BigInt(digits.length-1-i);
      count++;
      for(let j=Math.min(positive.length,coefficients.length-1);j>0;j--) {
        const term=(positive[j-1]<<exponent)&mask;
        positive[j]=((positive[j]||0n)+term)&mask;
      }
      while(positive.length>1 && positive.at(-1)===0n) positive.pop();
      for(let j=Math.min(reciprocal.length,jMax);j>0;j--) {
        const term=(reciprocal[j-1]>>exponent)/BigInt(order-j+1);
        reciprocal[j]=(reciprocal[j]||0n)+term;
      }
      while(reciprocal.length>1 && reciprocal.at(-1)===0n) reciprocal.pop();
    }
    let base=0n,slopeLo=0n,slopeHi=error,low=0n,co=0n;
    for(let j=0;j<reciprocal.length;j++) {
      const v=reciprocal[j], den=BigInt(order-j);
      base+=v;
      if(count<capacity) { slopeLo+=v/den; slopeHi+=ceilDiv(v,den); }
    }
    for(let j=0;j<positive.length;j++) {
      low=(low+positive[j]*coefficients[j])&mask;
      co=(co+positive[j]*increment[j])&mask;
    }
    if(count===capacity) slopeHi=0n;
    const future=1n<<BigInt(h), nonlinear=ceilDiv(slopeHi,future*(future-1n));
    return {base,upper:base+error,slopeLo,slopeHi,nonlinear,count,low,
      increment:co&((1n<<BigInt(end-h))-1n)};
  }
  let totalNodes=0, maxWidth=1, height=start;
  const stages=[];
  for(let h=start;h<maxHeight && frontier.length;) {
    const ordinaryEnd=Math.min(maxHeight,2*h+1,h+Math.max(4,h-guardBits),h+16384);
    const end=adaptive ? sharedAnchorEnd(h,ordinaryEnd,frontier) : ordinaryEnd;
    check(h<end && end<=ordinaryEnd,"invalid window endpoint");
    const sharedHeight=Math.min(h,Math.ceil((end+64)/2));
    check(2*sharedHeight+1>=end,"shared-prefix degree");
    const Sparam=windowParameters(p,p,1,end),Tparam=windowParameters(q,q-2,3,end);
    const result=[],widthAt=Array(end-h+1).fill(0);
    const mask=(1n<<BigInt(end-h))-1n;
    const prefixMask=(1n<<BigInt(sharedHeight+1))-1n;
    const middleBits=h-sharedHeight, middleMask=(1n<<BigInt(middleBits))-1n;
    const leftAnchors=new Map(),rightAnchors=new Map(),pairData=new Map();
    if(sharedHeight<h) for(const [sx,ty] of frontier) {
      const a=sx&prefixMask, b=ty&prefixMask;
      let second=pairData.get(a);
      if(!second) { second=new Map(); pairData.set(a,second); }
      let info=second.get(b);
      if(!info) { info={count:0,blocks:new Map()}; second.set(b,info); }
      info.count++;
    }
    function sharedAnchor(bits, parameters, cache) {
      const prefix=bits&prefixMask;
      let value=cache.get(prefix);
      if(value===undefined) {
        value=anchor(prefix,parameters,sharedHeight,end);
        cache.set(prefix,value);
      }
      return value;
    }
    function middleInfo(bits) {
      const word=bits>>BigInt(sharedHeight+1);
      if(word===0n) return {word,rev:0n,count:0};
      const digits=word.toString(2);
      check(digits.length<=middleBits,"middle overflow");
      const rev=BigInt("0b"+digits.split("").reverse().join(""))<<BigInt(middleBits-digits.length);
      return {word,rev,count:digits.replaceAll("0","").length};
    }
    let nodes=0;
    for(const [sx,ty] of frontier) {
      const S=sharedAnchor(sx,Sparam,leftAnchors), T=sharedAnchor(ty,Tparam,rightAnchors);
      const before=T.low-S.low;
      check((before&prefixMask)===0n,"shared low digits");
      const u=middleInfo(sx),v=middleInfo(ty);
      const carry=(before>>BigInt(sharedHeight+1))+T.increment*v.word-S.increment*u.word;
      check((carry&middleMask)===0n,"known middle carry");
      const sc=S.count+u.count,tc=T.count+v.count;
      check(sc<=p && tc<=q-2,"middle capacity");
      let full=[{c:(carry>>BigInt(middleBits))&mask,
        lo:S.base-T.upper-T.nonlinear+((S.slopeLo*u.rev)>>BigInt(h))-upShift(T.slopeHi*v.rev,h),
        hi:S.upper-T.base+S.nonlinear+upShift(S.slopeHi*u.rev,h)-((T.slopeLo*v.rev)>>BigInt(h)),
        s:0n,t:0n,sc,tc}];
      const group=pairData.get(sx&prefixMask)?.get(ty&prefixMask);
      const cache=group?.count>1 ? group.blocks : null;
      const slopeBits=(S.slopeHi>T.slopeHi ? S.slopeHi : T.slopeHi).toString(2).length;
      for(let first=h;first<end && full.length;) {
        const bound=Math.min(end,first+26), bits=bound-first;
        const drop=Math.max(0,slopeBits-bound-19), smallMask=(1n<<BigInt(bits))-1n;
        const sinc=bounded(S.increment&smallMask),tinc=bounded(T.increment&smallMask);
        let levels=cache?.get(first);
        if(!levels) {
          levels=[];
          for(let at=first;at<=bound;at++) {
            const den=at+drop,exp=den+1;
            levels.push({stail:bounded(upShift(S.slopeHi,den)),ttail:bounded(upShift(T.slopeHi,den)),
              sl:bounded(S.slopeLo>>BigInt(exp)),su:bounded(upShift(S.slopeHi,exp)),
              tl:bounded(T.slopeLo>>BigInt(exp)),tu:bounded(upShift(T.slopeHi,exp))});
          }
          if(cache) cache.set(first,levels);
        }
        const nextFull=[];
        for(const base of full) {
          let lower=base.lo>>BigInt(drop),upper=upShift(base.hi,drop);
          const left=-BigInt(base.sc<p ? levels[0].stail : 0);
          const right=BigInt(base.tc<q-2 ? levels[0].ttail : 0);
          if(lower<left) lower=left;
          if(upper>right) upper=right;
          if(lower>upper) { nodes++; widthAt[first-h]++; continue; }
          let current=[{c:bounded(base.c&smallMask),lo:bounded(lower),hi:bounded(upper),
            s:0,t:0,rs:0,rt:0,sc:base.sc,tc:base.tc}];
          for(let j=0;j<=bits && current.length;j++) {
            if(j<bits || bound===end) { nodes+=current.length; widthAt[first+j-h]+=current.length; }
            const next=[],bit=2**j,L=levels[j];
            for(const b of current) {
              if((j<bits || bound===end) &&
                (b.lo>(b.tc<q-2 ? L.ttail : 0) || b.hi< -(b.sc<p ? L.stail : 0))) continue;
              if(j===bits) {
                const integer=base.c+T.increment*BigInt(b.t)-S.increment*BigInt(b.s);
                check((integer&smallMask)===0n,"full block carry");
                nextFull.push({c:integer>>BigInt(bits),
                  lo:base.lo+((S.slopeLo*BigInt(b.rs))>>BigInt(bound))-upShift(T.slopeHi*BigInt(b.rt),bound),
                  hi:base.hi+upShift(S.slopeHi*BigInt(b.rs),bound)-((T.slopeLo*BigInt(b.rt))>>BigInt(bound)),
                  s:base.s|(BigInt(b.s)<<BigInt(first-h)),t:base.t|(BigInt(b.t)<<BigInt(first-h)),
                  sc:b.sc,tc:b.tc});
                continue;
              }
              const mismatch=b.c&1;
              for(let t=0;t<2;t++) {
                const s=t^mismatch;
                if(b.sc+s>p || b.tc+t>q-2) continue;
                const residue=b.c+(t?tinc:0)-(s?sinc:0);
                check(residue%2===0,"small block carry");
                next.push({c:residue/2,lo:b.lo+(s?L.sl:0)-(t?L.tu:0),
                  hi:b.hi+(s?L.su:0)-(t?L.tl:0),s:s?b.s+bit:b.s,t:t?b.t+bit:b.t,
                  rs:2*b.rs+s,rt:2*b.rt+t,sc:b.sc+s,tc:b.tc+t});
              }
            }
            current=next;
          }
        }
        full=nextFull;
        first=bound;
      }
      for(const b of full) result.push([sx|(b.s<<BigInt(h+1)),ty|(b.t<<BigInt(h+1))]);
    }
    const peak=widthAt.reduce((a,x)=>Math.max(a,x),0);
    const last=h+widthAt.findLastIndex(x=>x>0);
    maxWidth=Math.max(peak,maxWidth);
    totalNodes+=nodes;
    stages.push({start:h,end,parents:frontier.length,nodes,peak,last,remaining:result.length,
      sharedHeight,ordinaryAnchors:leftAnchors.size,exceptionalAnchors:rightAnchors.size});
    frontier=result;
    h=end;
    height=end;
  }
  const summary={ordinary:p,exceptional:q-2,R,maxHeight,guardBits,extraBits,nodes:totalNodes,
    peak:maxWidth,remaining:frontier.length,stages};
  return {summary,height,frontier};
}


function sharedAnchorEnd(start, ordinaryEnd, frontier) {
  if (frontier.length < 64 || start < 256) return ordinaryEnd;
  const limit=Math.min(2048,Math.floor(start/8));
  const desired=Math.max(16,Math.ceil(frontier.length/8));
  let margin=0;
  for (;;) {
    const end=margin ? Math.min(ordinaryEnd,2*(start-margin)-64) : ordinaryEnd;
    const height=Math.min(start,Math.ceil((end+64)/2));
    const mask=(1n<<BigInt(height+1))-1n;
    const distinct=new Set();
    for(const [ordinary] of frontier) {
      distinct.add(ordinary&mask);
      if(distinct.size>desired) break;
    }
    if(distinct.size<=desired || margin>=limit) return end;
    margin=margin===0 ? 32 : Math.min(limit,2*margin);
  }
}

function initialFrontier(R) {
  const minimum=1n<<BigInt(R);
  return [[minimum,minimum]];
}

function replayLinearWindows(p,q,R,heads,maxHeight,guardBits=24,extraBits=115) {
  return replayWindowSegment(p,q,R,heads,maxHeight,guardBits,extraBits,
    R,initialFrontier(R),false).summary;
}

// Each segment starts with every prefix carried from the preceding segment.
// Only the initial minimum bit can be supplied as a starting condition.
function replayWindowSegments(p,q,R,segments) {
  const summaries=[];
  let height=R, frontier=initialFrontier(R);
  for(const options of segments) {
    if(!frontier.length) break;
    if(options.maxHeight<=height) throw Error("segments must increase in height");
    const state=replayWindowSegment(p,q,R,options.heads,options.maxHeight,
      options.guardBits,options.extraBits,height,frontier,options.adaptive===true);
    summaries.push(state.summary);
    height=state.height;
    frontier=state.frontier;
  }
  return summaries;
}

module.exports={replayLinearWindows,replayWindowSegments};
