"use strict";
const fs=require("node:fs");
const path=require("node:path");
const directory=path.resolve(process.argv[2]);
const math=require(path.join(directory,"high_horizon.cjs"));
const {check}=require(path.join(directory,"high47.cjs"));
const {pricesFor}=require(path.join(directory,"47-degree-replay.cjs"));
const lowerHorizon=function lowerHorizon(st,w) {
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
const runOuter=function runOuter(source, math, check, pricesFor, lowerHorizon) {
  const part=source.slice(source.indexOf("namespace MathFleet.W114.ZeroThree.Branch61Compact"),source.indexOf("end MathFleet.W114.ZeroThree.Branch61Compact"));
  const table=name=>JSON.parse(part.match(new RegExp(`private def ${name} :[^\\n]*?:= #(\\[[^\\n]*\\])`))[1]);
  const factors=table("factors"),cutoffs=table("cutoffs"),vectors=table("explicitPrices");
  const regex=/^def (p\d+|cut\d+) := (cut|packetCut) (0x[\da-f]+|\(\d+,\d+,\d+,\[[\d,]+\]\)) (0x[\da-f]+|0) \[([^\]]*)\]/gm;
  const declarations=[...part.matchAll(regex)];
  if(declarations.length!==171)throw Error("Expected 171 actual proof checkpoints, got "+declarations.length);
  const index=new Map(),ceil=(x,d)=>(x+d-1n)/d,max=(a,b)=>a>b?a:b;
  const key=s=>[s.level,s.b,s.D,s.X.join(".")].join("/");
  const statistics={groups:0,rows:0,terminals:0,boundaries:0,elided:0,divisors:{1:0,8:0,32:0},oldBits:0,newBits:0};
  for(const [,name,kind,encoded,rawCursor,dependencies] of declarations){
    let root;
    if(kind==="cut"){
      const code=BigInt(encoded),xs=[];let state=code/16384n;
      while(state){xs.push(factors[Number(state%128n)-1]);state/=128n;}
      root={level:Number(code%64n),b:Math.max(...xs),c:0,D:String(1n<<(code/64n%256n)),X:xs};
    }else{
      const [,level,b,D,X]=encoded.match(/^\((\d+),(\d+),(\d+),(\[.*\])\)$/);
      root={level:+level,b:+b,c:0,D,X:JSON.parse(X)};
    }
    const cutKeys=new Set([...dependencies.matchAll(/A (\w+)/g)].map(m=>{if(!index.has(m[1]))throw Error("Forward cut "+m[1]);return key(index.get(m[1]))}));
    index.set(name,root);let cursor=BigInt(rawCursor);const stack=[root];
    while(stack.length){
      const st=stack.pop();
      if(cutKeys.has(key(st))){statistics.boundaries++;continue;}
      const D=BigInt(st.D),K=st.X.reduce((p,f)=>p*BigInt(f),3n);
      if(D>=2n*K){statistics.terminals++;continue}
      if(st.level<=0)throw Error("Nonterminal zero fuel");
      const op=Number(cursor%2048n);cursor/=2048n;
      const id=op%256,mode=(op>>8)%4,z=BigInt(id===0?st.b+1:cutoffs[id-1]),base=max(1024n,max(4n*(BigInt(st.b)+1n),ceil(128n*BigInt(st.X.length+1)*2n*K,2n*K-D)));
      const H=base*BigInt(op<1024?1:16),M=1n<<BigInt(23+ceil(2n*K,2n*K-D).toString(2).length),e=[7,13,17,19,31,61,89].find(p=>((1n<<BigInt(p))-1n)>=z);
      const floor=ceil(2n*M,H-1n),sorted=[...st.X].sort((a,b)=>a-b);
      const sortedState={...st,X:sorted};
      const sortedRows=math.primeRows(sortedState,max(z-1n,H));
      let costs;
      if(mode===3){costs=vectors[Number(cursor%64n)].map(BigInt);cursor/=64n;}
      else{
        const ps=pricesFor(sortedState,sortedRows,z,H,M,floor,mode===0?0:mode+1).slice(1);
        costs=st.X.map(f=>ps[sorted.indexOf(f)]);
      }
      const possible=sortedRows.filter(r=>r.q>BigInt(st.b)&&r.q<z&&![23n,137n,547n].includes(r.q));
      const full=possible.map(r=>({level:st.level-1,b:Number(r.q),c:0,D:String(D<<BigInt(r.k)),X:sorted.filter((_,i)=>!r.indices.includes(i)).concat([Number(r.q)]).sort((a,b)=>a-b)}));
      const w={z:String(z),H:String(H),e,scale:String(M),rate:String(floor),costs:costs.map(String),children:full};
      if(!check(st,w))throw Error("Original row disagrees "+name+" "+JSON.stringify(st)+" op="+op);
      const shorter=lowerHorizon(st,w);
      if(!check(st,shorter))throw Error("Shorter row disagrees "+name);
      statistics.rows++;statistics.divisors[shorter.shrink_divisor]++;
      statistics.oldBits+=H.toString(2).length;statistics.newBits+=BigInt(shorter.H).toString(2).length;
      const active=st.level===1?BigInt(st.b):max(BigInt(st.b),D/(2n*K-D));
      const kids=[];
      for(const r of possible){
        const chosen=new Set(r.indices.map(i=>sorted[i])),q=Number(r.q);
        const X=[q,...st.X.filter(f=>!chosen.has(f)).reverse()];
        const child={level:st.level-1,b:q,c:0,D:String(D<<BigInt(r.k)),X};
        if(r.q<=active){if(child.level<=0||6n*X.reduce((p,f)=>p*BigInt(f),1n)>BigInt(child.D))throw Error("Nonterminal omission");statistics.elided++;continue;}
        const order=st.X.reduce((v,f)=>v*2+(chosen.has(f)?1:0),0);
        kids.push({child,order,k:r.k});
      }
      kids.sort((a,b)=>a.order-b.order||a.k-b.k);
      stack.push(...kids.map(v=>v.child));
    }
    if(cursor!==0n)throw Error("Unused data in "+name+": "+cursor);
    statistics.groups++;
  }
  return statistics;
};
const source=fs.readFileSync(process.argv[3],"utf8");
console.log(JSON.stringify(runOuter(source,math,check,pricesFor,lowerHorizon),null,2));
