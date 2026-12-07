'use strict';
const {choose,perm,range,tr,inducedmap,bits,restrict,tetra}=require('./box.cjs');
function parseExact(s){return JSON.parse(s.replace(/"(?:[^"\\]|\\.)*"|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?/g,m=>/^-?\d{16,}$/.test(m)?JSON.stringify(m):m))}
function grams(rows,flags){
  const ids=new Map(flags.map((f,i)=>[f,i])),cells=new Map(),n=flags.length;
  return (a,b)=>{
    const i=ids.get(a),j=ids.get(b);
    if(i===undefined||j===undefined)throw Error('unknown flag '+a+','+b);
    const key=Math.min(i,j)*n+Math.max(i,j);
    if(!cells.has(key)){let v=0n;for(const row of rows)v+=BigInt(row[i])*BigInt(row[j]);cells.set(key,v)}
    return cells.get(key);
  };
}
function tails(n,s){
  const maps=perm(range(n).slice(s)).map(p=>inducedmap(n,[...range(s),...p]));
  return range(2**tr[n].length).map(m=>{const b=bits(m,n);return Math.min(...maps.map(p=>restrict(b,p)))});
}
function scorer(cert){
  const verts=range(7),coords=[],known=new Map();
  function coord(v){const key=v.join(',');if(!known.has(key)){known.set(key,coords.length);coords.push(inducedmap(7,v))}return known.get(key)}
  const d1=tails(4,1),d3=tails(5,3);
  const flags1=[...new Set(range(16).filter(m=>!tetra(bits(m,4),4)).map(m=>d1[m]))].sort((a,b)=>a-b);
  const g1=grams(cert.order7_s1_factors,flags1);
  const g3=[0,1].map(k=>{
    const flags=[...new Set(range(1024).filter(m=>(m&1)===k&&!tetra(bits(m,5),5)).map(m=>d3[m]))].sort((a,b)=>a-b);
    const rows=k?cert.order7_s3_edge_factors:cert.order7_s3_nonedge_factors;
    if(flags.length!==rows[0].length)throw Error('three-root catalog mismatch');
    return grams(rows,flags);
  });
  const g4=new Map(),g5=new Map();
  for(const [i,b] of cert.order6_blocks.entries()){
    const rows=cert.order6_factors_by_block[i];
    if(rows.length){if(b.s!==4||b.denominator!==720)throw Error('six-vertex block changed');g4.set(b.sigma,grams(rows,b.flags))}
  }
  for(const b of cert.order7_s5_blocks)if(b.factors.length)g5.set(b.type_mask,grams(b.factors,b.flags));
  const events={1:[],3:[],4:[],5:[]};
  for(const s of [1,3,4,5])for(const roots of perm(verts,s)){
    const rem=verts.filter(v=>!roots.includes(v));
    if(s<=3)for(const left of choose(rem,rem.length/2)){
      const right=rem.filter(v=>!left.includes(v));
      events[s].push([coord([...roots,...left]),coord([...roots,...right])]);
    }else events[s].push([coord(roots),rem.map(v=>coord([...roots,v]))]);
  }
  const weights=tr[7].map(e=>e.reduce((s,v)=>s|1<<v,0));
  return mask=>{
    const b=bits(mask,7);
    if(tetra(b,7))throw Error('tetrahedron in mask '+mask);
    const present=weights.filter((_,i)=>b[i]);let p0=0,p1=0;
    for(let i=0;i<present.length;i++)for(let j=0;j<i;j++){
      const z=present[i]&present[j];if(!z)p0++;else if(!(z&(z-1)))p1++;
    }
    const edge=BigInt(present.length)*144n*BigInt(cert.scale)**2n;
    const stat=BigInt(24*(9*p0-2*p1))*BigInt(cert.stationarity.tau_numerator);
    const cache=new Int32Array(coords.length).fill(-1);
    function val(i){if(cache[i]===-1)cache[i]=restrict(b,coords[i]);return cache[i]}
    let one=0n,t0=0n,t1=0n,four=0n,five=0n;
    for(const [a,c] of events[1])one+=g1(d1[val(a)],d1[val(c)]);
    for(const [a,c] of events[3]){const x=d3[val(a)],y=d3[val(c)];if(x&1)t1+=g3[1](x,y);else t0+=g3[0](x,y)}
    for(const [tag,out] of events[4]){const g=g4.get(val(tag));if(g)for(let i=0;i<out.length;i++)
      for(let j=0;j<i;j++)four+=2n*g(val(out[i]),val(out[j]));}
    const per5=new Map();
    for(const [tag,out] of events[5]){const sigma=val(tag),g=g5.get(sigma);
      if(g){const add=2n*g(val(out[0]),val(out[1]));five+=add;per5.set(sigma,(per5.get(sigma)||0n)+add)}}
    const parts=[edge,four,stat,36n*one,4n*t0,4n*t1];
    return {parts,five,per5,total:parts.reduce((s,x)=>s+x,five)};
  };
}
function controls(cert,price){
  for(const [m,target] of Object.entries(cert.exact_verification.direct_checks)){
    const r=price(+m);
    if(r.total!==BigInt(target.total_numerator)||r.parts.some((x,i)=>x!==BigInt(target.original_component_numerators[i])))throw Error('component mismatch at '+m);
    for(const [k,v] of Object.entries(target.five_root_numerators))if((r.per5.get(+k)||0n)!==BigInt(v))throw Error('five-root mismatch at '+m+'/'+k);
  }
  return Object.keys(cert.exact_verification.direct_checks).length;
}
module.exports={parseExact,scorer,controls};
