/** Independent initial capacities by deleting one point of the first physical four-term progression. */
export function capacities20() {
  const cap=new Uint8Array(1<<20);
  for(let w=1;w<cap.length;w++) {
    let d=1,hits=0;
    for(;3*d<20;d++) {
      hits=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));
      if(hits)break;
    }
    if(!hits)cap[w]=cap[w&(w-1)]+1;
    else {
      const b=hits&-hits;
      cap[w]=Math.max(cap[w^b],cap[w^(b<<d)],cap[w^(b<<(2*d))],cap[w^(b<<(3*d))]);
    }
  }
  return cap;
}


function population32(n) {
  n -= (n >>> 1) & 0x55555555;
  n = (n & 0x33333333) + ((n >>> 2) & 0x33333333);
  return (((n + (n >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}


export function cap23(){
  const cap=new Uint8Array(1<<23);
  for(let m=1;m<cap.length;m++){
    let free=true;
    for(let d=1;d<=7;d++)if(m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d))){free=false;break;}
    if(free)cap[m]=population32(m);
  }
  for(let b=1;b<cap.length;b*=2)for(let start=0;start<cap.length;start+=2*b)
    for(let j=0;j<b;j++)if(cap[start+j]>cap[start+b+j])cap[start+b+j]=cap[start+j];
  return cap;
}

export function partitionUpper(cap){
 const values=new Uint8Array(1<<23);
 for(let m=0;m<values.length;m++){
  let best=23;
  for(let k=3;k<=20;k++)best=Math.min(best,cap[m&((1<<k)-1)]+cap[m>>>k]);
  best=Math.min(best,cap[m&1]+cap[(m>>>1)&1048575]+cap[m>>>21],cap[m&3]+cap[(m>>>2)&1048575]+cap[m>>>22],cap[m&3]+cap[(m>>>2)&524287]+cap[m>>>21]);
  values[m]=best;
 }
 return values;
}
export function longRow(m){
  for(let d=7;d>0;d--){const starts=m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d));
    if(starts){const a=31-Math.clz32(starts),b=2**a;return [b,b<<d,b<<(2*d),b<<(3*d)];}}
  return null;
}
export function replayLong(cap,base,lower,from=0,to=cap.length){
  let calls=0,baseAccepts=0,lowerRejects=0,truncated=0,fullFree=0,rows=0;
  let maxPositive=0,maxNegative=0,queries=0,negatives=0,strictlyImproved=0;
  const hard=[],negHard=[];
  function decide(m,t,fuel){
    calls++;
    if(base[m]<=t){baseAccepts++;return true;}
    if(lower[m]>t){lowerRejects++;return false;}
    if(!fuel){truncated++;return false;}
    const r=longRow(m);if(r===null){fullFree++;return false;}rows++;
    return decide(m^r[0],t,fuel-1)&&decide(m^r[1],t,fuel-1)&&decide(m^r[2],t,fuel-1)&&decide(m^r[3],t,fuel-1);
  }
  for(let m=from;m<to;m++){
    let t=base[m];const before=t;
    while(t>0){
       const begin=rows,yes=decide(m,t-1,7),spent=rows-begin;queries++;
       if(!yes){negatives++;if(spent>maxNegative){maxNegative=spent;negHard.push([m,t-1,spent]);}break;}
       if(spent>maxPositive){maxPositive=spent;hard.push([m,t-1,spent]);}t--;
    }
    if(t!==cap[m])throw Error('wrong physical maximum '+m);
    if(t!==before)strictlyImproved++;
  }
  return {from,to,queries,negatives,strictlyImproved,calls,rows,baseAccepts,lowerRejects,truncated,fullFree,maxPositive,maxNegative,hard,negHard};
}
export function referenceTables() {
  const short=capacities20(), exact=cap23(), base=partitionUpper(short), lower=new Uint8Array(exact.length);
  for(let m=0;m<lower.length;m++)lower[m]=Math.max(short[m&1048575],short[(m>>>1)&1048575],short[(m>>>2)&1048575],short[m>>>3]);
  return {exact,base,lower};
}

if (typeof process !== 'undefined' && process.argv[1] && import.meta.url === (await import('node:url')).pathToFileURL(process.argv[1]).href) {
  const {exact,base,lower}=referenceTables();
  console.log(JSON.stringify(replayLong(exact,base,lower),null,2));
}
