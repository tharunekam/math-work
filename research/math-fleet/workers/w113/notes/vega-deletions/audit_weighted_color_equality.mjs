import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function audit(guard) {
  function ok(condition,label) { if(!condition)throw Error(label); }
  const rowText=guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
  const rows=[...rowText.matchAll(/\| (\d+) => (\d+)/g)].map((m,i)=>{ok(+m[1]===i,'row label');return +m[2]});
  const n=rows.length, V=Array.from({length:n},(_,i)=>i), full=(1<<n)-1;
  ok(n===13,'original order');
  const bit=(m,i)=>(m>>i)&1, adj=(i,j)=>bit(rows[i],j);
  const vertices=m=>V.filter(i=>bit(m,i)), add=a=>a.reduce((x,y)=>x+y,0);
  const dot=(a,b)=>add(a.map((x,i)=>x*b[i])), mass=(w,m)=>dot(w,V.map(i=>bit(m,i)));
  const M=V.map(i=>V.map(j=>BigInt(adj(i,j))));
  function determinant(a) {
    a=a.map(row=>row.slice());
    let sign=1n,old=1n;
    for(let k=0;k<a.length-1;k++){
      let p=k;while(p<a.length&&!a[p][k])p++;
      if(p===a.length)return 0n;
      if(p!==k){[a[k],a[p]]=[a[p],a[k]];sign=-sign}
      const pivot=a[k][k];
      for(let i=k+1;i<a.length;i++){
        for(let j=k+1;j<a.length;j++){
          const z=a[i][j]*pivot-a[i][k]*a[k][j];
          ok(z%old===0n,'Bareiss exact division');a[i][j]=z/old;
        }
        a[i][k]=0n;
      }
      old=pivot;
    }
    return sign*a[a.length-1][a.length-1];
  }
  const det=determinant(M);ok(det===-12n,'determinant');
  const inverse=V.map(i=>V.map(j=>{
    const minor=M.filter((_,r)=>r!==j).map(row=>row.filter((_,c)=>c!==i));
    const cofactor=((i+j)%2?-1n:1n)*determinant(minor);
    ok((12n*cofactor)%det===0n,'integral inverse scaling');
    return Number(12n*cofactor/det);
  }));
  for(const i of V)for(const j of V){
    ok(dot(V.map(k=>adj(i,k)),inverse.map(row=>row[j]))===12*Number(i===j),'left inverse');
    ok(dot(inverse[i],V.map(k=>adj(k,j)))===12*Number(i===j),'right inverse');
  }
  const q=inverse.map(add);ok(q.every(v=>v>0)&&add(q)===35,'regular weight');
  const E=V.flatMap(i=>V.filter(j=>i<j&&adj(i,j)).map(j=>[i,j]));
  ok(E.length===28&&V.every(i=>!adj(i,i)&&V.every(j=>adj(i,j)===adj(j,i))),'simple graph');
  const ind=m=>E.every(([i,j])=>!(bit(m,i)&&bit(m,j)));
  const bip=m=>{
    const colour=Array(n).fill(0);
    for(const i of vertices(m)){
      if(colour[i])continue;
      colour[i]=1;const todo=[i];
      while(todo.length){
        const a=todo.pop();
        for(const b of vertices(m&rows[a])){
          if(colour[a]===colour[b])return false;
          if(!colour[b]){colour[b]=-colour[a];todo.push(b)}
        }
      }
    }
    return true;
  };
  function tri(mask) {
    const sets=[0,0,0];
    function assign(left) {
      if(!left)return true;
      let pivot=-1,score=-1;
      for(const v of vertices(left)){
        const unavailable=sets.filter(c=>Boolean(rows[v]&c)).length;
        const s=16*unavailable+vertices(rows[v]&left).length;
        if(s>score){pivot=v;score=s}
      }
      const next=left^(1<<pivot);
      for(let col=0;col<3;col++){
        if(sets[col]&rows[pivot])continue;
        const empty=sets[col]===0;
        sets[col]|=1<<pivot;
        if(assign(next))return true;
        sets[col]^=1<<pivot;
        if(empty)break;
      }
      return false;
    }
    return assign(mask);
  }
  const S=Array.from({length:full+1},(_,i)=>i);
  let reached=1, old=0;
  while (reached!==old) {old=reached;for(const i of vertices(old))reached|=rows[i]}
  ok(reached===full&&!bip(full),'connected non-bipartite graph');
  const subsets=S.filter(ind), bipartite=S.filter(bip), three=S.filter(tri);
  const maximal=family=>{const F=new Set(family);return family.filter(m=>V.every(i=>bit(m,i)||!F.has(m|(1<<i))))};
  const B=maximal(bipartite), T=maximal(three);
  const groups=T.map(m=>full^m);
  const canonical=[1,2,4,5,6,7,8,9,10].map(i=>1<<i).concat([9,6144]).sort((a,b)=>a-b);
  ok(subsets.length===177&&bipartite.length===4831&&B.length===68&&three.length===8183&&T.length===11,'complete colorability census');
  ok(JSON.stringify(groups.slice().sort((a,b)=>a-b))===JSON.stringify(canonical),'three-color complements');
  const stars=E.map(([i,j])=>rows[i]|rows[j]);
  ok(new Set(stars).size===28&&V.every(i=>ind(rows[i])),'triangle-free distinct unions');
  const coef=E.map(([i,j])=>q[i]*q[j]);ok(add(coef)===210,'two-color dual sum');
  for(const i of V)ok(add(coef.filter((_,k)=>bit(stars[k],i)))===144,'cover coordinate');
  ok(Math.max(...B.map(m=>mass(q,m)))===24&&B.filter(m=>mass(q,m)===24).every(m=>stars.includes(m)),'center bipolar mass');
  let rays=V.map(i=>({unit:i,neg:0,g:V.map(j=>Number(i===j))}));
  for(const neg of subsets)if(neg){
    const nb=vertices(neg).reduce((r,i)=>r|rows[i],0);
    rays.push({unit:null,neg,g:V.map(i=>bit(nb,i)-bit(neg,i))});
  }
  function tight_bipartite_components(g){
    const colors=Array(n).fill(0);let bipartiteCount=0;
    for(const a of V)if(!colors[a]){
      colors[a]=1;let isBip=true,queue=[a];
      while(queue.length){
        const i=queue.pop();
        for(const j of vertices(rows[i])){
          if(g[i]+g[j]!==0)continue;
          if(colors[j]===colors[i])isBip=false;
          if(!colors[j]){colors[j]=-colors[i];queue.push(j)}
        }
      }
      if(isBip)bipartiteCount++;
    }
    return bipartiteCount;
  }
  const classified=rays.map(row=>{
    const {g}=row,a=dot(q,g);
    ok(a>0&&E.every(([i,j])=>g[i]+g[j]>=0),'dual feasibility');
    const numer=inverse.map(v=>dot(v,g.map(z=>a-35*z)));
    ok(add(numer)===0,'zero mass perturbation');
    return {...row,a,numer,norm:add(numer.map(Math.abs)),denom:24*a,tightNullity:tight_bipartite_components(g)};
  });
  const rankCounts={};for(const g of classified)rankCounts[g.tightNullity]=(rankCounts[g.tightNullity]??0)+1;
  classified.sort((x,y)=>y.norm*x.denom-x.norm*y.denom);
  const first=classified[0];
  const winners=classified.filter(x=>x.norm*first.denom===first.norm*x.denom);
  const second=classified.find(x=>x.norm*first.denom<first.norm*x.denom);
  ok(winners.every(x=>x.norm===104*x.denom&&x.tightNullity===1),'max directions');
  ok(same(winners.map(x=>x.unit),[0,3,11,12]),'winners');
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b)}
  const endpoints=[];
  for(const g of winners){
    const d=g.numer.map(v=>{ok(v%12===0,'integer direction');return v/12});
    const end=q.map((v,i)=>32*v+d[i]);
    const maxWeight=Math.max(...bipartite.map(s=>mass(end,s)));
    ok(d[g.unit]===-32&&q[g.unit]===1&&end.every(x=>x>=0)&&end.filter(x=>x===0).length===1,'end of simplex ray');
    ok(add(end)===1120&&maxWeight===770&&add(d.map(Math.abs))===208,'endpoint sharp');
    const starSlopes=stars.map(s=>mass(d,s));
    ok(Math.max(...starSlopes)===2,'edge union slope');
    endpoints.push({unit:g.unit,integer_direction:d,end_numerators_over_1120:end,
      maximum_bipartite_numerator:maxWeight,L1_distance_numerator:208,maximum_covered_edge_slope:2});
  }
  const conflicts=[];
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
    const x=endpoints[i],y=endpoints[j],entries=V.filter(k=>x.integer_direction[k]*y.integer_direction[k]<0);
    ok(entries.length>0,'L1 incompatibility');conflicts.push([x.unit,y.unit,entries]);
  }
  const id3=groups.map(g=>vertices(g)), ext=classified.filter(v=>v.tightNullity===1);
  return {determinant:Number(det),regular_numerators:q,independent:subsets.length,bipartite:bipartite.length,
    maximal_bipartite:B.length,three_colorable:three.length,three_color_maximals:T.length,
    three_color_complement_groups:id3,rays:classified.length,minimum_q_dot_generator:Math.min(...classified.map(r=>r.a)),
    tight_kernel_dimensions:rankCounts,extreme_rays:ext.length,positive_unit_extremes:ext.filter(x=>x.unit!==null).length,
    signed_extremes:ext.filter(x=>x.unit===null).length,largest_norm:'104',second_distinct_norm:(second.norm/24)+'/'+(second.denom/24),
    endpoints,sign_conflicts:conflicts,three_color_distance_sharpness:'all eleven group masses equal, or one above 1/11 and the other ten equally below 1/11'};
}

const guard=readFileSync(new URL('../c00-sharpness/C00PrimitiveGuard.lean',import.meta.url),'utf8');
const hash=createHash('sha256').update(guard).digest('hex');
if(hash!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b')throw Error('Changed original graph');
console.log(JSON.stringify(audit(guard),null,2));
