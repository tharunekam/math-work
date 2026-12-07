'use strict';
const {choose,perm,range,tr,inducedmap,bits,restrict,tetra}=require('./box.cjs');
function mapBits(p){
  const l=Math.min(p.length,10),a=new Uint32Array(2**l),b=new Uint32Array(2**(p.length-l));
  for(let j=0;j<p.length;j++){const q=p[j],tab=q<l?a:b,bit=1<<(q<l?q:q-l);for(let k=0;k<tab.length;k++)if(k&bit)tab[k]+=2**j}
  return m=>a[m&((1<<l)-1)]+b[m>>>l];
}
function canon(s,l){
  const ops=perm(range(l).slice(s)).map(q=>mapBits(inducedmap(l,[...range(s),...q])));
  return m=>{let b=m;for(const op of ops)b=Math.min(b,op(m));return b};
}
function orbitGram(block,ops,canonical){
  const {type,flags,rows}=block,n=flags.length,idx=new Map(flags.map((v,i)=>[v,i]));
  const action=ops.filter(p=>p.root(type)===type).map(p=>flags.map(f=>{
    const i=idx.get(canonical(p.flag(f)));if(i===undefined)throw Error('invalid automorphism');return i;
  }));
  const cells=new Map(),orbit=new Map();
  function cell(a,b){const key=Math.min(a,b)*n+Math.max(a,b);
    if(!cells.has(key)){let v=0n;for(const r of rows)v+=BigInt(r[a])*BigInt(r[b]);cells.set(key,v)}
    return cells.get(key);
  }
  return (f,g)=>{const a=idx.get(canonical(f)),b=idx.get(canonical(g));
    if(a===undefined||b===undefined)throw Error('invalid rooted flag');
    const key=Math.min(a,b)*n+Math.max(a,b);if(!orbit.has(key)){let v=0n;for(const p of action)v+=cell(p[a],p[b]);orbit.set(key,v)}return orbit.get(key);
  };
}
function types(s,l,blocks,canonical){
  const ops=perm(range(s)).map(p=>({root:mapBits(inducedmap(s,p)),flag:mapBits(inducedmap(l,[...p,...range(l).slice(s)]))}));
  const g=new Map(blocks.map(b=>[b.type,orbitGram(b,ops,canonical)]));
  return range(2**tr[s].length).map(q=>{
    for(const p of ops){const t=p.root(q),h=g.get(t);if(h)return {type:t,at:(a,b)=>h(p.flag(a),p.flag(b))}}
    return null;
  });
}
function scorer(cert){
  const V=range(7),byType={},events={1:[],3:[],4:[],5:[]},coords=[],ids=new Map();
  function coord(v){const k=v.join(',');if(!ids.has(k)){ids.set(k,coords.length);coords.push(inducedmap(7,v))}return ids.get(k)}
  function standard(s,l,rows,type){const ct=canon(s,l),root=inducedmap(l,range(s));
    const flags=[...new Set(range(2**tr[l].length).filter(m=>!tetra(bits(m,l),l)&&restrict(bits(m,l),root)===type).map(ct))].sort((a,b)=>a-b);
    return {type,flags,rows};}
  byType[1]=types(1,4,[standard(1,4,cert.order7_s1_factors,0)],canon(1,4));
  byType[3]=types(3,5,[standard(3,5,cert.order7_s3_nonedge_factors,0),standard(3,5,cert.order7_s3_edge_factors,1)],canon(3,5));
  const four=cert.order6_blocks.flatMap((b,i)=>{
    const rows=cert.order6_factors_by_block[i];if(!rows.length)return [];
    if(b.s!==4||b.denominator!==720)throw Error('unexpected active six-vertex block');return [{type:b.sigma,flags:b.flags,rows}];
  });
  byType[4]=types(4,5,four,m=>m);
  byType[5]=types(5,6,cert.order7_s5_blocks.filter(b=>b.factors.length).map(b=>({type:b.type_mask,flags:b.flags,rows:b.factors})),m=>m);
  for(const s of [1,3,4,5])for(const root of choose(V,s)){
    const rest=V.filter(v=>!root.includes(v)),qs=[];
    if(s===1||s===3){for(const a of choose(rest,rest.length/2))if(a[0]===rest[0])qs.push([coord([...root,...a]),coord([...root,...rest.filter(v=>!a.includes(v))])])}
    else for(const [a,b] of choose(rest,2))qs.push([coord([...root,a]),coord([...root,b])]);
    events[s].push([coord(root),qs]);
  }
  const vertices=tr[7].map(e=>e.reduce((s,i)=>s|1<<i,0)),scale=BigInt(cert.scale),tau=BigInt(cert.stationarity.tau_numerator);
  const buf=new Int32Array(coords.length),bit=new Uint8Array(35),seen=new Uint8Array(35);
  return m=>{
    const lo=m>>>0,hi=Math.floor(m/4294967296);for(let i=0;i<32;i++)bit[i]=(lo>>>i)&1;for(let i=32;i<35;i++)bit[i]=(hi>>>(i-32))&1;
    let ec=0,p0=0,p1=0;for(let i=0;i<35;i++)if(bit[i]){for(let j=0;j<ec;j++){const o=vertices[i]&seen[j];if(!o)p0++;else if(!(o&(o-1)))p1++}seen[ec++]=vertices[i]}
    for(let i=0;i<coords.length;i++){const v=coords[i];let k=0;for(let j=v.length-1;j>=0;j--)k=2*k+bit[v[j]];buf[i]=k}
    const parts=[BigInt(ec)*144n*scale**2n,0n,BigInt(24*(9*p0-2*p1))*tau,0n,0n,0n],per5=new Map();
    for(const s of [1,3,4,5])for(const [r,qs] of events[s]){
      const g=byType[s][buf[r]];if(!g)continue;let v=0n;for(const [a,b] of qs)v+=g.at(buf[a],buf[b]);
      if(s===1)parts[3]+=72n*v;else if(s===3)parts[g.type===0?4:5]+=8n*v;else if(s===4)parts[1]+=2n*v;
      else per5.set(g.type,(per5.get(g.type)||0n)+2n*v);
    }
    let total=parts.reduce((a,b)=>a+b,0n);for(const v of per5.values())total+=v;return {parts,per5,total,edges:ec,p0,p1};
  };
}
module.exports={scorer};
