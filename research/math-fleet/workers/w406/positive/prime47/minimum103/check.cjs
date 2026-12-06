#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path");
const base=__dirname;
const rows=JSON.parse(fs.readFileSync(path.join(base,"../short/exact-price-and-successor-checks.json"),"utf8")).files[0].states;
const lower=JSON.parse(fs.readFileSync(path.join(base,"certificates.json"),"utf8"));
const by=new Map(rows.map(r=>[r.id,r]));
const epsilon=1n<<100n;
const omit=new Set([23n,137n,547n]);
const prod=xs=>xs.reduce((u,f)=>u*BigInt(f),1n);
const B=r=>2n*3n**BigInt(r.threes+1)*prod(r.factors);
const primal=x=>{if(x<2n)return false;for(let d=2n;d*d<=x;++d)if(x%d===0n)return false;return true};
const check=(p,msg)=>{if(!p)throw Error(msg)};
let lowerEdges=0,upperEdges=0,prices=0,lowerPrices=0;
const forced=new Set(["369501"]),support=new Set();
for(const entry of lower){
  const row=by.get(String(entry.id)),c=BigInt(row.threes),D=BigInt(row.scale),twice=B(row),q=BigInt(entry.cut);
  check(forced.has(row.id)&&D<twice,"lower row is not forced or is terminal");
  const m=BigInt(entry.exponent),mers=(1n<<m)-1n;
  check(q<=mers && primal(mers) && !omit.has(mers),"Mersenne obstruction");
  let sum=0n,threes=0n;const used=new Set();
  for(const a of entry.resources){
    const p=BigInt(a.q),j=BigInt(a.j);
    check(primal(p)&&q<=p&&a.k>=1&&j<=c&&((1n<<BigInt(a.k))*3n**j*prod(a.U)===p+1n),"incorrect resource price");
    for(const f of a.U){check(row.factors.includes(Number(f))&&!used.has(f),"overlapping factor");used.add(f)}
    check(a.U.length||j>0n,"empty price charge");threes+=j;
    sum+=2n*epsilon/(p-1n);++lowerPrices;
  }
  check(threes<=c,"rate overbooked");
  const T=6n*q-1n>2097153n?6n*q-1n:2097153n,V=3n*((1n<<m)-2n);
  const margin=twice*(V*epsilon+8n*T*epsilon+sum*T*V+T*V)-(twice-D)*T*V*epsilon;
  check(margin>=0n && String(margin)===entry.margin,"strict budget still possible");
  for(const edge of row.edges){
    const child=by.get(edge.child);check(BigInt(child.lower)<=q,"edge outside forced prefix");
    forced.add(edge.child);++lowerEdges;
  }
}
for(const r of rows){
  const b=BigInt(r.lower),z=BigInt(r.cutoff),H=BigInt(r.horizon),e=BigInt(r.exponent),
    c=BigInt(r.threes),D=BigInt(r.scale),M=BigInt(r.denominator),rate=BigInt(r.rate),cost=r.costs.map(BigInt);
  check(r.level>0 && M>0n&&H>=2n&&e>=2n&&D<B(r),"invalid scalar state");
  check(rate*(H-1n)>=2n*M&&cost.every(a=>a*(H-1n)>=2n*M),"scalar floors");
  const T=H<6n*z-1n?H:6n*z-1n,base=T>2097153n?T:2097153n,V=3n*((1n<<e)-2n);
  const A=c*rate+cost.reduce((a,v)=>a+v,0n),den=base*V*M*epsilon,twice=B(r);
  check(twice*(den/base+8n*den/V+A*(den/M)+den/epsilon)<(twice-D)*den,"primal budget");
  for(let k=0n;k<e;++k){const m=(1n<<k)-1n;check(m<z||!primal(m)||omit.has(m),"Mersenne upper");}
  const found=[];
  for(let mask=0;mask<(1<<r.factors.length);++mask){
    const fs=r.factors.filter((_,i)=>mask&(1<<i)), u=prod(fs),paid=cost.reduce((a,v,i)=>a+(mask&(1<<i)?v:0n),0n);
    for(let j=0n;j<=c+1n;++j){
      const seed=2n*3n**j*u-1n;
      check(!(j>=1n && (b+1n<z?b+1n:z)<=seed && seed<=(z-1n>H?z-1n:H) &&
        seed%2097152n===1n && primal(seed)),"special seed");
      if(j>c)continue;
      for(let k=1n;k<=BigInt((H>z?H:z).toString(2).length);++k){
        const p=(1n<<k)*3n**j*u-1n;
        if(p>H&&p>=z)break;
        if(!primal(p))continue;
        if(p>=z&&p<=H&&(j||fs.length)){check((paid+j*rate)*(p-1n)>=2n*M,"price guard");++prices;}
        if(b<p&&p<z&&!omit.has(p)){
          const X=r.factors.filter(f=>!fs.includes(f)).concat(Number(p)).sort((a,b)=>a-b);
          const matched=rows.filter(s=>s.level===r.level-1&&s.lower===Number(p)&&s.threes===Number(c-j)&&
            BigInt(s.scale)===D*(1n<<k)&&String(s.factors)===String(X));
          check(matched.length===1,"successor missing from fixed finite family");
          found.push(matched[0].id);++upperEdges;
        }
      }
    }
  }
  check(String(found.sort())===String(r.edges.map(e=>e.child).sort()),"successor inventory");
  const key=JSON.stringify([r.level,r.lower,r.threes,r.scale,r.factors]);
  check(!support.has(key),"non-distinct support states");support.add(key);
}
check(forced.size===12&&support.size===12&&lowerEdges===11&&upperEdges===11,"support cardinality");
console.log(JSON.stringify({minimum:12,lower_edges:lowerEdges,upper_edges:upperEdges,priced_states:rows.length,
  compulsory_price_terms:lowerPrices,upper_price_terms:prices,branching_certificates:lower.length,
  state_ids:[...forced].sort()},null,2));
