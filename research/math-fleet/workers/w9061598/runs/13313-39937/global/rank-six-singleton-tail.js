"use strict";

// Initial survivors of the exact 33,554,433 cutoff walk at commit 0e0c1cfd059b40ffd02dd654c86cd492450e2197.
// Bits reference the ascending prefix primes. This contains all 103 rows; no random sampling takes place.
const initialPrimes = [3967,19423,20641,41281,79873,82561,82567,126943,131071,155383,165133,330271,524287,852031,1048573,1321063,3408127,4194271,6816253,10568671,13632511,16248703,17811901,33554167];
const initialMasks = [16777215,8388607,12582911,4194303,14680063,6291455,10485759,2097151,15728639,7340031,11534335,3145727,13631487,5242879,9437183,1048575,16252927,7864319,12058623,3670015,14155775,5767167,9961471,1572863,15204351,6815743,11010047,2621439,13107199,4718591,8912895,524287,16515071,8126463,12320767,3932159,14417919,6029311,10223615,1835007,15466495,7077887,11272191,2883583,13369343,4980735,9175039,786431,15990783,7602175,11796479,3407871,13893631,5505023,9699327,1310719,14942207,6553599,10747903,2359295,12845055,4456447,8650751,262143,8257535,4063231,6160383,1966079,7208959,3014655,5111807,917503,7733247,3538943,5636095,1441791,6684671,2490367,4587519,393215,7995391,3801087,5898239,1703935,6946815,2752511,4849663,7471103,3276799,5373951,6422527,16449535,8060927,12255231,3866623,14352383,5963775,10158079,1769471,15400959,7012351,15925247,7536639];
function makeModel(options) {
const scale = 10n**15n;
const rootCutoff = options.cutoff;
const unknownFloor = 2**43;
const marks = [10321,13313,39937];

function roundedUp(n,d) { return (n+d-1n)/d; }
function rational(n,d=1n) { return [BigInt(n),BigInt(d)]; }
function add([a,b],[c,d]) { return [a*d+b*c,b*d]; }
function subtract([a,b],[c,d]) { return [a*d-b*c,b*d]; }
function multiply([a,b],[c,d]) { return [a*c,b*d]; }
function ratio([a,b],[c,d]) { return [a*d,b*c]; }
function scaled([a,b]) { return roundedUp(scale*a,b); }
function harmonic(ps) { return ps.reduce((s,p)=>add(s,rational(1,p)),rational(0)); }
const one = rational(1);
const smallPrimes = [];
for(let i=2;i<=151;i++) if(smallPrimes.every(p=>i%p!==0)) smallPrimes.push(i);

const witnesses = new Map();
function survives(n) {
  if(witnesses.has(n)) return witnesses.get(n);
  if(!Number.isSafeInteger(n)||n<2) throw Error("invalid candidate for certificate");
  let yes=true;
  for(const p of smallPrimes) {
    if(p*p>n) break;
    if(n%p===0){yes=false;break;}
  }
  if(yes && n>151*151) {
    const modulus=BigInt(n);
    let odd=modulus-1n,twos=0;
    while(odd%2n===0n){odd/=2n;twos++;}
    for(const a of [2n,3n,5n,7n]) {
      let v=1n, power=a, exp=odd;
      while(exp>0n) {
        if(exp%2n===1n) v=v*power%modulus;
        power=power*power%modulus;
        exp/=2n;
      }
      if(v===1n||v===modulus-1n) continue;
      let found=false;
      for(let j=1;j<twos;j++){
        v=v*v%modulus;
        if(v===modulus-1n){found=true;break;}
      }
      if(!found){yes=false;break;}
    }
  }
  witnesses.set(n,yes);
  return yes;
}

function geometric(q) {
  const p=BigInt(q);
  return roundedUp(scale*(2n*p-1n),p*(p-1n));
}
const paths=new Map();
function path(q,depth=4) {
  const key=depth+","+q;
  if(paths.has(key)) return paths.get(key);
  let bound;
  if(depth===0 || q>options.pathThreshold) bound=geometric(q);
  else {
    let next=geometric(62*q-1);
    for(const factor of [2,8,32]){
      const candidate=factor*q-1;
      if(survives(candidate)){const s=path(candidate,depth-1); if(s>next) next=s;}
    }
    bound=roundedUp(scale,BigInt(q))+next;
  }
  paths.set(key,bound);
  return bound;
}

const classes=[1,...marks];
for(let i=0;i<marks.length;i++) for(let j=i;j<marks.length;j++) {
  classes.push(marks[i]*marks[j]);
  if(options.degree===3) for(let k=j;k<marks.length;k++) classes.push(marks[i]*marks[j]*marks[k]);
}
const families=new Map();
function family(m,low) {
  if(!families.has(m)) {
    const values=[];
    for(let w=2*m;w<=rootCutoff;w*=2) {
      const q=w-1;
      if(q>=8192 && q%3===1 && survives(q)) values.push(q);
    }
    families.set(m,values);
  }
  return families.get(m).filter(q=>q>=low);
}
function subsets(tips,maximum) {
  const values=[[1,[]]];
  for(const p of tips) {
    const count=values.length;
    for(let i=0;i<count;i++) {
      const [m,others]=values[i];
      if(p<=maximum/m) values.push([p*m,[...others,p]]);
    }
  }
  return values;
}
function tipsOf(prefix) {
  let tips=[31,223,607];
  for(const q of prefix) tips=[...tips.filter(p=>(q+1)%p!==0),q];
  return tips;
}
function possibilities(tips,low,high) {
  const values=new Set();
  for(const [product] of subsets(tips,(high+1)/2)){
    for(const m of classes) if(m<=(high+1)/(2*product)){
      for(const q of family(product*m,low)) if(q<=high) values.add(q);
    }
  }
  return [...values].sort((a,b)=>a-b);
}
function knownUpper(tips,low) {
  const alpha=rational(2*low-1,low-1);
  const pure=new Set(classes.flatMap(m=>family(m,low)));
  const charged=new Map(tips.map(p=>[p,new Set()]));
  for(const [product,chosen] of subsets(tips,rootCutoff/2)){
    if(chosen.length===0) continue;
    for(const m of classes) if(m<=rootCutoff/(2*product)){
      for(const q of family(product*m,low)) for(const tip of chosen) charged.get(tip).add(q);
    }
  }
  let sum=[...pure].reduce((s,q)=>s+path(q),0n);
  for(const p of tips) {
    // Every omitted degree-three smooth product exceeds 10321^3.
    const unseen=Math.min(rootCutoff,2*p*Math.min(unknownFloor,10321**(options.degree+1))-1);
    let maximum=scaled(ratio(alpha,rational(unseen)));
    for(const q of charged.get(p)){const s=path(q);if(s>maximum)maximum=s;}
    sum+=maximum;
  }
  const s=harmonic(marks);
  const gigantic=harmonic([unknownFloor,1238926361552897,93461639715357977769163558199606896584051237541638188580280321n]);
  const mixed=ratio(gigantic,multiply(subtract(subtract(one,s),gigantic),subtract(one,s)));
  const tail=add(ratio(options.degree===2 ? multiply(multiply(s,s),s) : multiply(multiply(s,s),multiply(s,s)),subtract(one,s)),
    options.singleton ? subtract(mixed,gigantic) : mixed);
  const dyadic=multiply(multiply(alpha,rational(low+1,low)),rational(2,3));
  let singleton=rational(0);
  if(options.singleton) {
    for(const m of [unknownFloor,1238926361552897,93461639715357977769163558199606896584051237541638188580280321n]) {
      const u=ratio(dyadic,rational(m)), v=multiply(alpha,rational(4,3n*BigInt(low)));
      singleton=add(singleton,u[0]*v[1]<v[0]*u[1]?u:v);
    }
  }
  return sum+scaled(add(singleton,add(multiply(alpha,rational(4*classes.length,3n*BigInt(rootCutoff))),multiply(dyadic,tail))));
}
function prefixRatio(xs) {
  return xs.reduce((v,p)=>multiply(v,rational(p+1,p)),rational(4194304,4196191));
}
const largeFactor=add(one,rational(1,BigInt(unknownFloor)**2n));
const correction=[add(one,rational(1,2n**64n)),add(one,rational(1,10321n**4n)),
  add(one,rational(1,13313n**6n)),add(one,rational(1,39937n**6n)),
  largeFactor,largeFactor,largeFactor].reduce(multiply,one);
function prefixes(start,minimum,limit) {
  const queue=start.slice(),kept=[],stats={nodes:0,high:0,over:0,mass:0};
  while(queue.length){
    const xs=queue.pop(),tips=tipsOf(xs),ratioNow=prefixRatio(xs);
    const [a,b]=subtract(one,multiply(correction,ratioNow));
    if(a<0n) throw Error("prefix has unresolved multiplicative correction");
    const lower=scale*a/b;
    const first=Math.max(minimum,xs.at(-1)+1);
    stats.nodes++;
    for(const q of [...possibilities(tips,first,limit-1),limit]){
      if(knownUpper(tips,q)<lower){stats.mass++;break;}
      if(q===limit){kept.push(xs);stats.high++;break;}
      const [n,d]=multiply(ratioNow,rational(q+1,q));
      if(n>=d){stats.over++;continue;}
      queue.push([...xs,q]);
    }
  }
  return {kept,stats};
}
function summarize(result) {
  const rows=result.kept;
  return {stats:result.stats,minimumLength:Math.min(...rows.map(a=>a.length)),
    common:rows[0].filter(q=>rows.every(a=>a.includes(q))),
    union:[...new Set(rows.flat())].sort((a,b)=>a-b)};
}
function boundedExtension(old,goal,limit) {
  const queue=old.filter(a=>a.length<goal).slice(), added=new Set(), survivors=[];
  const stats={nodes:0,full:0,over:0,deficiency:0};
  let smallestGap=null;
  while(queue.length) {
    const xs=queue.pop(), tips=tipsOf(xs), inverse=prefixRatio(xs);
    const [a,b]=subtract(one,multiply(correction,inverse));
    if(a<0n) throw Error("unresolved correction");
    const lower=scale*a/b, start=Math.max(2**40-1,xs.at(-1)+1);
    stats.nodes++;
    for(const q of [...possibilities(tips,start,limit-1),limit]) {
      const upper=knownUpper(tips,q);
      if(upper<lower) {
        const gap=lower-upper;
        if(smallestGap===null||gap<smallestGap) smallestGap=gap;
        stats.deficiency++;break;
      }
      if(q===limit){survivors.push(xs);break;}
      const [n,d]=multiply(inverse,rational(q+1,q));
      if(n>=d){stats.over++;continue;}
      added.add(q);
      if(xs.length+1>=goal) stats.full++;
      else queue.push([...xs,q]);
    }
  }
  return {stats,survivors,added:[...added].sort((a,b)=>a-b),smallestGap:String(smallestGap)};
}
function continuation(row,minimum,limit) {
  const tips=tipsOf(row),[n,d]=subtract(one,multiply(correction,prefixRatio(row))),lower=scale*n/d;
  const known=[];
  for(const q of possibilities(tips,minimum,limit-1)){
    if(knownUpper(tips,q)<lower)break;
    known.push(q);
  }
  const upperAtLimit=knownUpper(tips,limit);
  if(upperAtLimit>=lower)throw Error("could not force the next simple");
  return {prefix:row,known,lower:String(lower),upperAtLimit:String(upperAtLimit)};
}
return {prefixes,summarize,boundedExtension,continuation};
}

function run() {
  const seed=initialMasks.map(mask=>initialPrimes.filter((q,i)=>(mask&2**i)!==0));
  const base=makeModel({cutoff:2**45,pathThreshold:1e11,degree:2});
  const medium=makeModel({cutoff:2**51,pathThreshold:1e14,degree:3});
  const sharpened=makeModel({cutoff:2**52,pathThreshold:1e14,degree:3,singleton:true});
  const a=base.prefixes(seed,33554433,2**33-1), b=base.prefixes(a.kept,2**33-1,2**40-1);
  const c=medium.boundedExtension(b.kept,32,2**45-1);
  const records=c.survivors.map(row=>sharpened.continuation(row,2**45-1,2**50-1));
  const pool=[...new Set([3,5,7,19,31,223,607,...b.kept.flat(),...c.added,...records.flatMap(r=>r.known)])].sort((a,b)=>a-b);
  return {baseline:b.stats,medium:c.stats,mediumSurvivors:c.survivors.length,records,pool};
}
console.log(JSON.stringify(run(),null,2));
