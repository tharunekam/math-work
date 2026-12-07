"use strict";
const path=require("node:path");
const fs=require("node:fs");
const [dir,packet,cursors]=process.argv.slice(2);
const {DegreeReader}=require(path.join(path.resolve(dir),"47-degree-replay.cjs"));
const read=new DegreeReader(fs.readFileSync(packet,"utf8"),JSON.parse(fs.readFileSync(cursors,"utf8")));
const {check:priceCheck}=require(path.join(path.resolve(dir),'high47.cjs'));
[read.bit,read.byte,read.index,read.next]=[348508,23362,133184,133384];
const plan=function lowerHorizon(st,w) {
  if(w.terminal)return null;
  const d=BigInt(st.D),twoK=6n*3n**BigInt(st.c)*st.X.reduce((p,f)=>p*BigInt(f),1n);
  const z=BigInt(w.z),e=BigInt(w.e),scale=BigInt(w.scale),old=w.costs.map(BigInt),rate=BigInt(w.rate);
  const maximum=(a,b)=>a>b?a:b,minimum=(a,b)=>a<b?a:b;
  function at(h,emit) {
    const floor=(2n*scale+h-2n)/(h-1n);
    const prices=old.map(p=>maximum(floor,p)),priceRate=maximum(rate,floor);
    const charge=BigInt(st.c)*priceRate+prices.reduce((s,a)=>s+a,0n);
    const t=maximum(2097153n,minimum(h,6n*z-1n)),v=3n*((1n<<e)-2n),unit=1n<<100n;
    const den=t*v*scale*unit;
    const left=twoK*(den/t+8n*(den/v)+charge*(den/scale)+den/unit);
    const ok=left<(twoK-d)*den;
    if(emit)return {...w,H:String(h),rate:String(priceRate),costs:prices.map(String)};
    return ok;
  }
  const bound=BigInt(w.H);
  for(const d of [32n,8n]) {
    const h=maximum(2n,bound/d); if(at(h,false)) return {...at(h,true),shrink_divisor:Number(d)};
  }
  return {...w,shrink_divisor:1};
};
const counters=function countKernel(st, xs, witness, counters, distinct){
  const H=BigInt(witness.H),z=BigInt(witness.z),twice=2n*BigInt(witness.scale);
  const map=new Map(st.X.map((f,i)=>[f,BigInt(witness.costs[i])]));
  const as=xs.map(f=>map.get(f)),factors=xs.map(BigInt);
  const b=BigInt(st.b),c=st.c;
  const comp=q=>{counters.composite++;distinct.add(q);};
  const upper=z-1n>H?z-1n:H;
  const low=b+1n<z?b+1n:z;
  function congruence(index,product){
    counters.congruenceNodes++;
    if(index===factors.length){
      counters.congruenceLeaves++;const q=6n*product-1n;
      if(q>=low&&q<=upper&&q%2097152n===1n)comp(q);return;
    }
    congruence(index+1,product);
    const next=product*factors[index];if(6n*next-1n<=upper)congruence(index+1,next);
  }
  function charges(index,product,paid){
    counters.chargeNodes++;
    if(index===factors.length){
      if(product===1n)return;
      let v=2n*product;
      for(let fuel=128;fuel>0;fuel--){
        counters.chargeLoop++;const q=v-1n;
        if(q>H)return;
        if(q<z){v*=256n*v-1n<z?256n:2n;continue;}
        if(twice<=paid*(q-1n))return;
        comp(q);v*=2n;
      }
      if(v-1n<=H)throw Error("Fuel exhausted");
      return;
    }
    charges(index+1,product,paid);
    const fp=product*factors[index],first=2n*fp-1n,s=paid+as[index];
    if(first>H||twice<=s*((first>z?first:z)-1n))return;
    charges(index+1,fp,s);
  }
  if(c===0){
    if(upper>=2097152n||low<=1n)congruence(0,1n);
    charges(0,1n,0n);
    return;
  }
  const subsets=cap=>{
    let list=[[1n,0n,0]];
    for(let i=factors.length-1;i>=0;i--){
      const extra=[];
      for(const [p,sum,size] of list){counters.selectionSteps++;if(p*factors[i]<=cap)extra.push([p*factors[i],sum+as[i],size+1]);}
      list=list.concat(extra);
    }
    return list;
  };
  const ss=subsets(upper+1n);
  for(let j=0;j<c+2;j++)for(const [product] of ss){
    counters.congruenceLeaves++;
    const q=2n*3n**BigInt(j)*product-1n;
    if(j>=1&&q>=low&&q<=upper&&q%2097152n===1n)comp(q);
  }
  const ps=subsets(H+1n),rate=BigInt(witness.rate);
  for(let j=0;j<=c;j++)for(const [product,sum,size] of ps){
    if(j===0&&!size)continue;
    const paid=BigInt(j)*rate+sum;let v=2n*3n**BigInt(j)*product;
    for(let fuel=(H+1n).toString(2).length;fuel>0;fuel--){
      counters.chargeLoop++;
      const q=v-1n;
      if(q>H||twice<=paid*(q-1n))break;
      if(q>=z)comp(q);v*=2n;
    }
  }
};
const trace=function measured(read,lowerHorizon,countKernel,root,limit){
  const fresh=()=>({chargeNodes:0,chargeLoop:0,congruenceNodes:0,congruenceLeaves:0,selectionSteps:0,composite:0});
  const original=fresh(),short=fresh(),oldQuery=new Set(),newQuery=new Set();
  const stack=[[root,752,root.X]], modes={};let rows=0,priced=0;
  while(stack.length&&rows<limit){
    const [st,parent,order]=stack.pop(),row=read.step(st,parent);rows++;
    if(row.terminal)continue;priced++;
    const newRow=lowerHorizon(st,row);
    if(!priceCheck(st,row)||!priceCheck(st,newRow))throw Error('Invalid price at '+st.b);
    modes[newRow.shrink_divisor]=(modes[newRow.shrink_divisor]??0)+1;
    countKernel(st,order,row,original,oldQuery);
    countKernel(st,order,newRow,short,newQuery);
    for(let i=row.children.length-1;i>=0;i--){
      const ch=row.children[i],retained=new Set(ch.X);
      const xp=st.c===0?[ch.b,...order.filter(f=>retained.has(f)).reverse()]:ch.X;
      if(xp.length!==ch.X.length||!xp.every(f=>retained.has(f)))throw Error("Factor-order mismatch");
      stack.push([ch,row.z,xp]);
    }
  }
  for(const q of newQuery)if(!oldQuery.has(q))throw Error("Unexpected new composite query "+q);
  return {visited_states:rows,priced_rows:priced,complete:stack.length===0,ending_cursor:read.position(),policy:modes,old:original,new:short,old_unique_composite_queries:oldQuery.size,new_unique_composite_queries:newQuery.size};
};
const root={level:41,b:191,c:0,D:'35184372088832',X:[13,43,47,61,127,151,191]};
const result=trace(read,plan,counters,root,30628);
if(!result.complete||result.visited_states!==30627||result.priced_rows!==23037||result.ending_cursor.join()!=='408651,26192,156221,156227')throw Error('Incomplete original prime-191 certificate');
console.log(JSON.stringify(result,null,2));
