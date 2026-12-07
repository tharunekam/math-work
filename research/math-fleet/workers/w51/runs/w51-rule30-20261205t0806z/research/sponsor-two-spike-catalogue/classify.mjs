// Exhaust all positive reference lengths for a fixed suffix using actual returns
// of the sponsor's finite moving strip. No candidate seed size is cut off.
import {readFileSync} from "node:fs";

const feeds = [0,0,0,3,0,3,0,3,0,0,1,2,1,3,1,3,0,0,3,1,2,2,2,3,0,1,2,3];
const ether = [278,17333,9765,32125,321,17251,9814,32213,277];
const gate = feeds.map(f => f | (f >>> 1));
const limit = 939524096;

function seed(offsets) {
  return offsets.reduce((x,i) => x | (1n << BigInt(i)), 0n);
}

function localFailure(time, state) {
  const D = time + 16;
  const profile = ether[1 + (time-1)%8];
  let prefix = 0n;
  for (let j=0;j<16;j++) {
    const site = j<8 ? j : 8+(j-8)%7;
    if ((profile >>> site)&1) prefix |= 1n << BigInt(j);
  }
  let row = prefix | (state<<16n);
  const head = [];
  for (let age=0;age<112;age++) {
    head.push(Number(row & 1n));
    row = (row>>1n) ^ (row | (row<<1n));
  }
  for (let i=0; i<96; i++) {
    if (!((D+i)%2 ? head[16+i] : head[14+i] | head[16+i])) return i;
  }
  return -1;
}

function partition(offsets) {
  const original=seed(offsets);
  let low=Number(original&0xffffffffn)|0;
  let mid=Number((original>>32n)&0xffffffffn)|0;
  let high=Number((original>>64n)&0xffffffffn)|0;
  let time=0, phase=0;
  function advance(end) {
    if (end<time) throw Error("Timeline went backwards");
    while(time<end) {
      high ^= (high<<1)|(high<<2)|(mid>>>31)|(mid>>>30);
      mid ^= (mid<<1)|(mid<<2)|(low>>>31)|(low>>>30);
      low ^= (low<<1)|(low<<2)|gate[phase];
      phase=phase===27 ? 0 : phase+1;
      time++;
    }
  }
  function state() {
    return (BigInt(high>>>0)<<64n)|(BigInt(mid>>>0)<<32n)|BigInt(low>>>0);
  }
  // The three longest cases have a larger first pass. All initial periods
  // are multiples of 28 and produce spike-count strides divisible by eight.
  const long=offsets.length===2 && ((offsets[0]===9 && offsets[1]===27) ||
    (offsets[0]===17 && (offsets[1]===39||offsets[1]===40)));
  let period=long?28672:224;
  let live=Array.from({length:period/7},(_,i)=>({n:i+3,fail:null}));
  let best=-1,winning=[],stages=[];
  while(live.length) {
    for(const x of live) {
      if(x.fail!==null) continue;
      advance(7*x.n-15);
      x.fail=localFailure(time,state());
    }
    advance(period);
    const difference=state()^original;
    let width=0;
    while(width<96 && !(difference & (1n<<BigInt(width)))) width++;
    const done=[], survivors=[];
    for(const x of live) {
      if(x.fail>=0 && x.fail<width) {
        done.push([x.n,x.fail]);
        if(x.fail>best) { best=x.fail; winning=[]; }
        if(x.fail===best) winning.push([x.n,period/7]);
      } else {
        survivors.push(x);
      }
    }
    stages.push({period,width,resolved:done,survivors:survivors.length});
    if(!survivors.length) break;
    if(2*period>limit) throw Error("Unclosed classes at "+offsets);
    live=survivors.concat(survivors.map(x=>({n:x.n+period/7,fail:null})));
    period*=2;
  }
  const count=stages.reduce((n,s)=>n+(period/s.period)*s.resolved.length,0);
  if(count!==period/7) throw Error("Incomplete residue partition");
  return {offsets,period,maximum_delay:best,winners:winning,stages};
}

function summarize(p) {
  return {offsets:p.offsets,period:p.period,maximum_delay:p.maximum_delay,
    winners:p.winners,classes:p.stages.reduce((n,s)=>n+s.resolved.length,0)};
}

function smallTwo(){let rows=[];for(let n=1;n<=2;n++){const D=1+7*n,spikes=20n+2n*((1n<<BigInt(7*n))-1n)/127n;let best=null,even=null,maxd=-1,nn=0;for(let k=0;k<=17;k++)for(let l=k+1;l<=43;l++){const Y=spikes|(1n<<BigInt(D+k))|(1n<<BigInt(D+l));let x=Y,old=0,stop=-1;for(let t=0;t<D+128;t++){let b=Number(x&1n),ok=t===0?!b:t%2?b:(old||b);if(!ok){stop=t;break;}if(t%2===0)old=b;x=(x>>1n)^(x|(x<<1n));}if(stop<0)throw Error("No finite failure");let d=stop-D;maxd=Math.max(maxd,d);const H=stop,Heven=H-H%2;if(Y<(1n<<BigInt(H))&&(!best||H-7*(n+4)>best.ex))best={n,k,l,H,ex:H-7*(n+4)};if(Y<(1n<<BigInt(Heven))&&(!even||Heven-7*(n+4)>even.ex))even={n,k,l,H:Heven,ex:Heven-7*(n+4)};nn++;}rows.push({n,pairs:nn,maxd,best,even});}return rows;}

const singles=[];
const pairs=[];
const full=[];
for(let k=0;k<=17;k++) {
  const single=partition([k]);
  singles.push(summarize(single));
  full.push(single);
  for(let ell=k+1;ell<=Math.min(43,single.maximum_delay);ell++) {
    const result=partition([k,ell]);
    pairs.push(summarize(result));
    full.push(result);
  }
}
const maximum=Math.max(...pairs.map(p=>p.maximum_delay));
const atMaximum=pairs.filter(p=>p.maximum_delay===maximum);
const report={singles,pairs,small_cases:smallTwo(),maximum_delay:maximum,
  maximizing_placements:atMaximum.map(p=>({offsets:p.offsets,winners:p.winners})),
  first_cut: "1+7*n",condition: "n>0; two distinct added sites; accepted horizon contains the whole seed"};
const serialized=JSON.stringify(report,null,2)+"\n";
if(process.argv[2]) {
  if(readFileSync(process.argv[2],"utf8").replaceAll("\r\n","\n")!==serialized) throw Error("Fitted intercept catalogue mismatch");
} else {
  process.stdout.write(serialized);
}
if(process.argv[3]) {
  const {writeFileSync}=await import("node:fs");
  writeFileSync(process.argv[3],JSON.stringify(full)+"\n");
}
