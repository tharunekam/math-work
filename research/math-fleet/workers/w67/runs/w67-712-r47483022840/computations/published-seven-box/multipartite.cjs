'use strict';
const {choose,perm,range,tr,pos,inducedmap,bits,restrict,tetra}=require('./box.cjs');
function partitions(sizes){
  const groups=[];
  function fill(left,p){
    if(p.length===3){groups.push(p);return}
    const i=p.length;
    for(const a of choose(left,sizes[i])){
      if(i&&sizes[i]===sizes[i-1]&&a[0]<p[i-1][0])continue;
      fill(left.filter(v=>!a.includes(v)),[...p,a]);
    }
  }
  fill(range(7),[]);return groups;
}
function required(parts){let m=0;for(const a of parts[0])for(const b of parts[1])for(const c of parts[2])m+=2**pos(7,[a,b,c]);return m}
function census(sizes){
  if(sizes.join('')==='115')return fivePair();
  const P=partitions(sizes)[0],base=required(P),choices=[],group=[];
  for(const ord of perm(range(3)))if(ord.every((j,i)=>sizes[j]===sizes[i]))
    for(const a of perm(P[ord[0]]))for(const b of perm(P[ord[1]]))for(const c of perm(P[ord[2]]))
      group.push(inducedmap(7,[...a,...b,...c]));
  for(const [i,part] of P.entries()){
    for(const pair of choose(part,2)){
      const opts=[0];for(const other of P.filter((v,j)=>j!==i))for(let mask=1;mask<2**other.length;mask++)
        opts.push(other.reduce((s,v,k)=>s+((mask>>k)&1)*2**pos(7,[...pair,v]),0));choices.push(opts);
    }
    for(const e of choose(part,3))choices.push([0,2**pos(7,e)]);
  }
  const qs=choose(range(7),4).map(v=>choose(v,3).reduce((m,e)=>m+2**pos(7,e),0)),low=qs.map(m=>m|0),high=qs.map(m=>Math.floor(m/4294967296));
  const seen=new Set(),rows=[];let candidates=0,valid=0;
  function visit(i,m){
    if(i<choices.length){for(const x of choices[i])visit(i+1,m+x);return}
    candidates++;const lo=m|0,hi=Math.floor(m/4294967296);
    for(let j=0;j<low.length;j++)if((lo&low[j])===low[j]&&(hi&high[j])===high[j])return;
    valid++;if(seen.has(m))return;
    const b=bits(m,7),orbit=new Set(group.map(q=>restrict(b,q)));for(const z of orbit)seen.add(z);
    rows.push([Math.min(...orbit),orbit.size]);
  }
  visit(0,base);if(valid!==seen.size||valid!==rows.reduce((s,r)=>s+r[1],0))throw Error('incomplete orbit partition');
  return {sizes,base,group:group.length,candidates,valid,rows:rows.sort((a,b)=>a[0]-b[0])};
}
function fivePair(){
  const V=range(5),E=choose(V,2),lookup=new Map(E.map((e,i)=>[e.join(','),i]));
  const perms=perm(V).map(p=>({t:inducedmap(5,p),e:E.map(q=>lookup.get(q.map(i=>p[i]).sort((a,b)=>a-b).join(',')))}));
  const maps=tr[5].map(q=>pos(7,q.map(i=>i+2))),old=new Set(),rows=[];
  const contains=tr[5].map(e=>choose(e,2).map(pair=>lookup.get(pair.join(','))));
  const wt=range(10).map(i=>3**i),x=E.map(e=>2**pos(7,[0,...e.map(i=>i+2)])),y=E.map(e=>2**pos(7,[1,...e.map(i=>i+2)]));
  const base=V.reduce((m,i)=>m+2**pos(7,[0,1,i+2]),0);
  let valid=0,outer=0,candidates=0;
  for(let h=0;h<1024;h++){
    const b=bits(h,5);if(tetra(b,5)||old.has(h))continue;outer++;
    const orb=new Set(perms.map(p=>restrict(b,p.t)));for(const z of orb)old.add(z);
    const aut=perms.filter(p=>restrict(b,p.t)===h),seen=new Uint8Array(3**10),tests=contains.filter((_,i)=>b[i]);
    const fixed=b.reduce((s,a,i)=>s+a*2**maps[i],base);candidates+=orb.size*3**10;
    for(let z=0;z<3**10;z++){
      if(seen[z])continue;let d=z;const c=wt.map(()=>{const k=d%3;d=Math.floor(d/3);return k});
      if(tests.some(([i,j,k])=>c[i]&&c[i]===c[j]&&c[i]===c[k]))continue;
      const orbit=new Set();for(const g of aut){let u=0,v=0;for(let i=0;i<10;i++){const t=c[g.e[i]];u+=t*wt[i];v+=(t?3-t:0)*wt[i]}orbit.add(u);orbit.add(v)}
      for(const k of orbit)seen[k]=1;
      const m=c.reduce((s,t,i)=>s+(t===1?x[i]:t===2?y[i]:0),fixed),n=orb.size*orbit.size;
      rows.push([m,n]);valid+=n;
    }
  }
  return {sizes:[1,1,5],base,group:240,candidates,valid,outer,rows:rows.sort((a,b)=>a[0]-b[0])};
}
module.exports={partitions,required,census};
