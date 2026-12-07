"use strict";

// The rank-five walk starts at the previously proved mandatory 3967.
function makeModel(options) {
const scale = 10n**15n;
const rootCutoff = options.cutoff;
const unknownFloor = 2**43;
const marks = [13313,39937];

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
      if(q>=3968 && q%3===1 && survives(q)) values.push(q);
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
    const unseen=Math.min(rootCutoff,2*p*Math.min(unknownFloor,13313**(options.degree+1))-1);
    let maximum=scaled(ratio(alpha,rational(unseen)));
    for(const q of charged.get(p)){const s=path(q);if(s>maximum)maximum=s;}
    sum+=maximum;
  }
  const s=harmonic(marks);
  const gigantic=harmonic([unknownFloor,1238926361552897,93461639715357977769163558199606896584051237541638188580280321n]);
  const tail=add(ratio(options.degree===2 ? multiply(multiply(s,s),s) : multiply(multiply(s,s),multiply(s,s)),subtract(one,s)),
    ratio(gigantic,multiply(subtract(subtract(one,s),gigantic),subtract(one,s))));
  const dyadic=multiply(multiply(alpha,rational(low+1,low)),rational(2,3));
  return sum+scaled(add(multiply(alpha,rational(4*classes.length,3*rootCutoff)),multiply(dyadic,tail)));
}
function prefixRatio(xs) {
  return xs.reduce((v,p)=>multiply(v,rational(p+1,p)),rational(4194304,4196191));
}
const largeFactor=add(one,rational(1,BigInt(unknownFloor)**2n));
const correction=[add(one,rational(1,2n**64n)),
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
    const lower=scale*a/b, start=Math.max(2**24-1,xs.at(-1)+1);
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
return {prefixes,summarize,boundedExtension};
}

function run() {
  const model=makeModel({cutoff:2**51,pathThreshold:1e14,degree:3});
  const initial=model.prefixes([[3967]],3968,2**24-1);
  const twelve=model.boundedExtension(initial.kept,12,2**45-1);
  const thirteen=model.boundedExtension(initial.kept,13,2**45-1);
  const first7933=initial.kept.filter(a=>a.includes(7933));
  const middle7933=model.prefixes(first7933,2**24-1,2**34-1);
  const final7933=model.prefixes(middle7933.kept,2**34-1,2**42-1);
  const pool=[...new Set([3,5,7,19,31,223,607,...initial.kept.flat(),...twelve.added])].sort((a,b)=>a-b);
  const pool13=[...new Set([...pool,...thirteen.added])].sort((a,b)=>a-b);
  return {initial:model.summarize(initial),twelve,thirteen,case7933:model.summarize(final7933),pool,pool13};
}
console.log(JSON.stringify(run(),null,2));
