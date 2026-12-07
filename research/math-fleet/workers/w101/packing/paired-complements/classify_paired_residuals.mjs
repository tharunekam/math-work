import fs from "node:fs";
import {fileURLToPath} from "node:url";
import {eventsFrom} from "../n51-diagonal/rectangle_interval_squares.mjs";

export function scalesOf(mask,prefix) {
  const bits=BigInt("0x"+mask);
  return Array.from({length:prefix},(_,i)=>i+1).filter(k=>bits & (1n<<BigInt(k-1)));
}

export function stripeCompatible(labels) {
  let reachable=1n,total=0;
  for(const k of labels)if(k%2){total+=k;reachable|=reachable<<BigInt(k);}
  return total%2===0 && Boolean(reachable & (1n<<BigInt(total/2)));
}

export function partitions(remaining,small,large) {
  const need=small*small/2;
  const eligible=remaining.filter(k=>2*k<=small).toReversed(),tail=Array(eligible.length+1).fill(0);
  for(let i=eligible.length-1;i>=0;i--)tail[i]=tail[i+1]+eligible[i]*eligible[i];
  function boundaryWidth(labels,side){
    let set=1n;
    for(const k of labels)set|=(set<<BigInt(k))|(set<<BigInt(2*k));
    return Boolean((set>>BigInt(side))&1n);
  }
  const masks=[];
  let area_matches=0,stripe_matches=0;
  const chosen=[];
  function visit(i,area){
    if(area===need){
      area_matches++;
      const left=chosen.slice().reverse(),right=remaining.filter(k=>!chosen.includes(k));
      if(!stripeCompatible(left)||!stripeCompatible(right))return;
      stripe_matches++;
      if(!boundaryWidth(left,small)||!boundaryWidth(right,large)||right.some(k=>2*k>large))return;
      const mask=ks=>ks.reduce((a,k)=>a|(1n<<BigInt(k-1)),0n).toString(16);
      masks.push([mask(left),mask(right)]);return;
    }
    if(i===eligible.length||area+tail[i]<need)return;
    const k=eligible[i];
    if(area+k*k<=need){chosen.push(k);visit(i+1,area+k*k);chosen.pop();}
    visit(i+1,area);
  }
  visit(0,0);
  return {area_matches,stripe_matches,masks};
}

export function residualGeometry(prefix,fixedMask,options={}) {
  const limit=options.cap??150000;
  const cache=options.cache??new Map(),result={prefix,fixedMask,empty:false,one:null,two:[],
    geometry_checks:0,nodes:0,unresolved:[],feasible:[],positive_boards:[]};
  const mask=((1n<<BigInt(prefix))-1n)^BigInt("0x"+fixedMask);
  const remaining=scalesOf(mask.toString(16),prefix);
  const area=remaining.reduce((s,k)=>s+2*k*k,0),largest=remaining.at(-1)??0;
  if(!remaining.length){result.empty=true;return result;}
  if(!stripeCompatible(remaining))return result;
  function check(side,hex){
    const key=side+"/"+hex;
    if(!cache.has(key)){
      const v=eventsFrom(side,side,hex,limit,true,"domino");
      const row={side,mask:hex,status:v.status,visits:v.visits,projected:v.complete,
        coordinate_nodes:v.geoNodes,solution:v.solution,partialFirstRow:v.partialFirstRow};
      cache.set(key,row);result.geometry_checks++;result.nodes+=v.visits;
      if(v.solution)result.positive_boards.push(row);
    }
    return cache.get(key);
  }
  const single=Math.sqrt(area);
  if(Number.isInteger(single)&&single%2===0&&single>=2*largest){
    const row=check(single,mask.toString(16));result.one=[single,row.status];
    if(row.status==="witness")result.feasible.push([row]);
    else if(row.status!=="excluded")result.unresolved.push([row]);
  }
  function count(hex){let v=BigInt("0x"+hex),n=0;while(v){v&=v-1n;n++;}return n;}
  for(let small=2;2*small*small<=area;small+=2){
    const large=Math.sqrt(area-small*small);
    if(!Number.isInteger(large)||large%2||large<2*largest)continue;
    const p=partitions(remaining,small,large),t={sides:[small,large],area_matches:p.area_matches,
      stripe_matches:p.stripe_matches,candidates:p.masks.length,excluded_first:0,excluded_other:0,
      partial:0,full:0};
    for(const pair of p.masks){
      const d=count(pair[0])<=count(pair[1])?0:1;
      const a=check(t.sides[d],pair[d]);
      if(a.status==="excluded"){t.excluded_first++;continue;}
      const b=check(t.sides[1-d],pair[1-d]);
      if(b.status==="excluded"){t.excluded_other++;continue;}
      if(a.status==="witness"&&b.status==="witness"){t.full++;result.feasible.push([a,b]);}
      else{t.partial++;result.unresolved.push([a,b]);}
    }
    result.two.push(t);
  }
  return result;
}

export function disjointSmallBoardUnions(prefix,known){
  const full=(1n<<BigInt(prefix))-1n,cards=new Map();
  for(const row of known){
    const mask=BigInt("0x"+row.mask);
    if((mask&~full)!==0n)continue;
    const labels=scalesOf(row.mask,prefix);
    if(3*labels.length>prefix||!stripeCompatible(scalesOf((full^mask).toString(16),prefix)))continue;
    cards.set(row.mask,mask);
  }
  const small=[...cards],unions=new Map();
  function build(start,mask,chosen){
    for(let i=start;i<small.length;i++){
      const [key,add]=small[i];
      if(mask&add)continue;
      const on=mask|add,next=chosen.concat(key);
      if(!unions.has(on.toString(16)))unions.set(on.toString(16),next);
      build(i+1,on,next);
    }
  }
  build(0,0n,[]);
  return [...unions].map(([mask,boards])=>({mask,boards}));
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const [m,mask,out,limit]=process.argv.slice(2);
  fs.writeFileSync(out,JSON.stringify(residualGeometry(Number(m),mask,{cap:Number(limit??150000)}),null,2)+"\n");
}
