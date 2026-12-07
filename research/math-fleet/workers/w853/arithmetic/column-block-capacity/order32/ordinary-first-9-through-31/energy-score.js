"use strict";

// Minimum of a directed integer logarithmic score with a fixed displacement
// budget and prescribed first labels. Infinity means no legal completion.
function energyOracle(n, maxEnergy, prices, intercept) {
  const N=n-1;
  if(N<1||N>31||!Number.isSafeInteger(maxEnergy)||maxEnergy<0)throw Error("input bound");
  const bound=Math.max(...prices.flat().map(Math.abs));
  if(!prices.flat().every(Number.isSafeInteger)||!Number.isSafeInteger(intercept)||
     !Number.isSafeInteger(N*bound+Math.abs(intercept)))throw Error("integer score range");
  const full=2**N-1, floors=new Map(), values=new Map();
  let recorded=0;
  function geometry(mask) {
    let v=floors.get(mask);
    if(v!==undefined)return v;
    let occupied=0;
    for(let bits=mask;bits;bits&=bits-1)occupied++;
    let next=occupied+1,min=0;
    for(let d=1;d<=N;d++)if(!(mask&(1<<(d-1)))){min+=(d-next)**2;next++;}
    v={label:occupied+1,min};floors.set(mask,v);return v;
  }
  function minimum(mask, budget) {
    const g=geometry(mask);
    if(budget<g.min)return Infinity;
    if(mask===full)return 0;
    // Every completion cost has the parity of the increasing completion.
    budget-=(budget-g.min)%2;
    const key=mask*(maxEnergy+1)+budget,found=values.get(key);
    if(found!==undefined)return found;
    let best=Infinity;
    const k=g.label;
    for(let bits=full^mask;bits;bits&=bits-1){
      const bit=bits&-bits,d=32-Math.clz32(bit),next=budget-(d-k)**2;
      if(next<0)continue;
      const tail=minimum(mask|bit,next);
      best=Math.min(best,prices[d][k]+tail);
    }
    values.set(key,best);recorded++;return best;
  }
  function lower(prefix) {
    let mask=0,energy=0,value=intercept;
    for(let i=0;i<prefix.length;i++){
      const d=prefix[i],bit=1<<(d-1);
      if(!Number.isInteger(d)||d<1||d>N||(mask&bit))throw Error("invalid prefix");
      mask|=bit;energy+=(d-i-1)**2;value+=prices[d][i+1];
    }
    return value+minimum(mask,maxEnergy-energy);
  }
  return {lower,states:()=>recorded};
}

function scores(n, reference, natural, logBounds) {
  const unit=1n<<70n, P=BigInt(reference.permanent), divisor=P*unit, trillion=1000000000000n;
  const floor=(num,den)=>num>=0n?num/den:-((-num+den-1n)/den);
  const b=Array.from({length:n},(_,d)=>d<reference.inner.length?reference.inner[d]:d);
  const prices=Array.from({length:n},()=>Array(n).fill(0));
  for(let d=1;d<n;d++)for(let k=1;k<n;k++){
    const lo=logBounds(BigInt(k),BigInt(b[d]))[0];
    prices[d][k]=Number(floor(trillion*BigInt(reference.weights[d])*lo,divisor));
  }
  return {prices,intercept:Number(floor(trillion*logBounds(P,BigInt(natural))[0],unit))};
}
function prove(n,maxEnergy,natural,refs,logBounds,depth) {
  const oracles=refs.map(ref=>{
    const {prices,intercept}=scores(n,ref,natural,logBounds);
    return energyOracle(n,maxEnergy,prices,intercept);
  });
  const facts=[1n];for(let i=1;i<n;i++)facts.push(facts[i-1]*BigInt(i));
  const counts={high:0n,reference:0n,open:0n},cells={high:0,reference:0,open:0};
  const referenceLeaves=[],openPrefixes=[];
  function terminal(type,prefix) {
    cells[type]++;counts[type]+=facts[n-1-prefix.length];
  }
  function visit(prefix){
    for(let i=0;i<oracles.length;i++){
      const score=oracles[i].lower(prefix);
      if(score===Infinity){terminal("high",prefix);return;}
      if(score>0){terminal("reference",prefix);referenceLeaves.push({prefix,reference:i,score});return;}
    }
    if(prefix.length>=depth){terminal("open",prefix);openPrefixes.push(prefix);return;}
    for(let d=1;d<n;d++)if(!prefix.includes(d))visit(prefix.concat(d));
  }
  visit([]);
  if(counts.high+counts.reference+counts.open!==facts[n-1])throw Error("incomplete cover");
  return {n,maxEnergy,depth,scale:"1000000000000",cells,counts:Object.fromEntries(
    Object.entries(counts).map(([k,v])=>[k,String(v)])),referenceLeaves,openPrefixes,
    memoStates:oracles.map(x=>x.states())};
}
module.exports={energyOracle,scores,prove};
if(require.main===module){
  const n=31,ref=require("./order31-swap12.json"),occupancy=require("../../natural-occupancy-21-36.json").find(r=>r.n===n);
  const nat={permanent:occupancy.naturalPermanent,weights:["0",...occupancy.occupancyNumerators],inner:[0]};
  console.log(JSON.stringify(prove(n,174,nat.permanent,[nat,ref],require("../tangent").logBounds,3)));
}
