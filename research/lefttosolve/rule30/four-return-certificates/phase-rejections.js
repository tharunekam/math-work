'use strict';
const rec=[1,3,4,6,7,9,15,16,24,25,27,29,34,36,37,39,41,43,48,49,51,54,55,58,60,63,64,66,69,70,72,74,77,79,80,82,84,86,90,91,93,100,103,104,106,108,111,112,114,119,120,122,124,127,128,133,135,137];
const R=[0,4,30643585028,32212254724,34359738368,51539607552,51539607556,65487765508,68719476736,68719476740,83751862276,100931731460,103079215108,120259084288,120259084292];
function decode(hex,width){
  let u=Array.from({length:width},(_,i)=>Number(BigInt('0x'+hex)>>BigInt(i)&1n));
  const a=[];
  for(let i=0;2*i+1<width;i++){
    a.push(u[2*i+1]);
    u=u.map((v,j)=>v^((u[j-1]||0)|(u[j-2]||0)));
  }
  return a;
}
function phaseTable(short,wide){
  const observations=new Map;
  for(const row of short.samples)observations.set(row.time,decode(row.frontHex,88));
  const wideRows=wide.samples.slice();
  // Complete at most eight literal physical ticks from any recorded state
  // to a nearby screened half-size, including a checkpoint four ticks short.
  const known=new Set(wideRows.map(z=>z.time));
  for(const row of wide.samples){
    let x=BigInt('0x'+row.state);
    const mask=(1n<<BigInt(wide.width))-1n;
    for(let k=1;k<=8;k++){
      x=(x^((x<<1n)|(x<<2n)))&mask;
      const time=row.time+k;
      if(known.has(time)||!R.includes(time))continue;
      const bits=decode(x.toString(16),wide.width),j=bits.indexOf(1);
      wideRows.push({time,state:x.toString(16),firstWhiteFailure:j<0?null:j});
      known.add(time);
    }
  }
  for(const row of wideRows){
    const newBits=decode(row.state,wide.width),old=observations.get(row.time);
    if(old&&old.some((v,i)=>newBits[i]!==v))throw Error('prefix mismatch');
    const j=newBits.indexOf(1);if((j<0?null:j)!==row.firstWhiteFailure)throw Error('first-failure mismatch');
    observations.set(row.time,newBits);
  }
  const dead=new Set(), pins=new Map(), active=new Set();
  const key=(r,m)=>r+':'+m, mod=(m,r)=>m%2**Math.min(r,50);
  // All samples in this computation are less than 2^40. At higher precision
  // they already equal their residue. Child paths with observations thus
  // stay safely below 2^53; empty sibling counts use only powers of two.
  const support=(r,m)=>{for(let k=37;k<=r;k++)active.add(key(k,mod(m,k)));};
  for(const [m,a] of observations){
    if(!R.includes(mod(m,37)))continue;
    for(let j=0;j<a.length;j++){
      const site=2*j+1, r=rec.findIndex(x=>x>=site);
      if(r<37)continue;
      if(rec[r]===site){
        support(r,m);const keep=(Math.floor(m/2**r)%2)^a[j],k=key(r,mod(m,r));
        if(pins.has(k)&&pins.get(k)!==keep)throw Error('two conflicting physical witnesses');
        pins.set(k,keep);
      }else if(a[j]){
        support(r,m);dead.add(key(r,mod(m,r)));
      }
    }
  }
  function maxCount(r,m,last){
    if(dead.has(key(r,m)))return 0;
    if(r===last)return 1;
    if(!active.has(key(r,m))){
      const halving=rec.slice(r,last).filter(n=>n&1).length;
      return 2**(last-r-halving);
    }
    const high=maxCount(r+1,m+2**r,last),low=maxCount(r+1,m,last);
    if(!(rec[r]&1))return low+high;
    return pins.has(key(r,m))?(pins.get(key(r,m))?high:low):Math.max(low,high);
  }
  const ranks=[];
  for(let r=37;r<=58;r++)ranks.push({rank:r,maximum_half_size_phase_count:R.reduce((s,m)=>s+maxCount(37,m,r),0)});
  const witnesses=R.filter(m=>m>4).map(m=>{const i=observations.get(m)?.indexOf(1)??-1;return [m,i<0?null:i]});
  const m=witnesses.find(z=>z[1]===null);
  const next=m?m[0]:2**37;
  return {number_positive_circumferences_checked_through:2*next-1,unique_positive_agreement:8,
    phase_witnesses:witnesses,maximal_counts:ranks,distinct_forced_rejections:dead.size,
    known_record_child_choices:pins.size,upper_density_numerator:ranks.at(-1).maximum_half_size_phase_count,
    upper_density_power_of_two_denominator:59};
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs'),read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
  console.log(JSON.stringify(phaseTable(read(process.argv[2]),read(process.argv[3])),null,2));
}
