"use strict";
function replay(){
  const result={schema:1,dimensions:[],subsets:0,balanced_colourings:0,lower_bounds:0,exhaustive_label_minima:0,literal_repairs:0,uniform_charge_checks:0};
  const ck=(b,msg)=>{if(!b)throw Error(msg)};
  const pc=x=>{let t=0;while(x){x&=x-1;t++}return t};
  const choose2=x=>x*(x-1)/2;
  let seed=9125; const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  for(let m=2;m<=6;m++){
    const K=1<<m, L=[], index=new Map(),faces=[];
    for(let x=0;x<K;x++)for(let j=0;j<m;j++)if(!(x>>j&1)&&pc(x)%2===0){index.set(x*m+j,L.length);L.push([x,x^(1<<j)])}
    const edge=(x,j)=>index.get((x&~(1<<j))*m+j);
    for(let x=0;x<K;x++)for(let j=0;j<m;j++)for(let k=j+1;k<m;k++)if(!(x&(1<<j|1<<k))){
      const p=[edge(x,j),edge(x^(1<<k),j),edge(x,k),edge(x^(1<<j),k)].filter(e=>e!==undefined);
      ck(p.length===2&&L[p[0]].some(v=>L[p[1]].includes(v)),"template");
      faces.push(p);
    }
    ck(4*L.length===m*K,"density");
    const uniform=Array(L.length).fill(0);for(const [a,b] of faces){uniform[a]++;uniform[b]++}
    ck(uniform.every(x=>x===m-1),"uniform incidence");result.uniform_charge_checks+=L.length;
    function check(D,T,exhaustive){
      const degree=Array(K).fill(0),incident=Array.from({length:K},()=>[]),pair=Array.from({length:L.length},()=>[]),labels=Array(L.length).fill(-1),present=new Set(D);
      for(const e of D)for(const v of L[e]){degree[v]++;incident[v].push(e)}
      for(const a of incident)for(let j=1;j<a.length;j+=2){pair[a[j-1]].push(a[j]);pair[a[j]].push(a[j-1])}
      for(const e of D)if(labels[e]<0){labels[e]=0;let q=[e];for(let k=0;k<q.length;k++)for(const f of pair[q[k]]){if(labels[f]<0){labels[f]=1-labels[q[k]];q.push(f)}else ck(labels[f]!==labels[q[k]],"even pairing cycle")}}
      const deg0=Array(K).fill(0);for(const e of D)if(labels[e]===0)for(const v of L[e])deg0[v]++;
      ck(degree.every((d,v)=>Math.abs(2*deg0[v]-d)<=1),"balance");result.balanced_colourings++;
      const lower=degree.reduce((a,d)=>a+choose2(d>>1)+choose2((d+1)>>1),0);
      const actual=faces.filter(([a,b])=>present.has(a)&&present.has(b)&&labels[a]===labels[b]).length;
      ck(lower===actual,"face lower bound equality");result.lower_bounds++;
      if(exhaustive&&D.length<=12){let min=Infinity;for(let mask=0;mask<1<<D.length;mask++){let lab=new Map(D.map((e,j)=>[e,mask>>j&1]));let h=faces.filter(([a,b])=>lab.has(a)&&lab.has(b)&&lab.get(a)===lab.get(b)).length;min=Math.min(min,h)}ck(min===lower,"independent label minimum");result.exhaustive_label_minima++}
      if(T){
        const row=new Set(T);
        const kept=(e,b)=>e!==undefined&&(!present.has(e)||labels[e]!==b);
        let h=0,z=0;
        for(let x=0;x<K;x++)for(let j=0;j<m;j++)for(let k=j+1;k<m;k++)if(!(x&(1<<j|1<<k)))for(let b=0;b<2;b++){
          const count=[edge(x,j),edge(x^(1<<k),j),edge(x,k),edge(x^(1<<j),k)].filter(e=>kept(e,b)).length;ck(count<4,"horizontal square");if(!count)h++;
        }
        for(let x=0;x<K;x++)for(let j=0;j<m;j++)if(!(x>>j&1)){
          const e=edge(x,j),count=Number(row.has(x))+Number(row.has(x^(1<<j)))+Number(kept(e,0))+Number(kept(e,1));ck(count<4,"mixed square");if(!count)z++;
        }
        ck(h===lower,"literal vacancy");let z0=0;for(let x=0;x<K;x++)for(let j=0;j<m;j++)if(!(x>>j&1)&&edge(x,j)===undefined&&!row.has(x)&&!row.has(x^(1<<j)))z0++;
        ck(z===z0,"mixed vacancy");result.literal_repairs++;
      }
      result.subsets++;
      return lower;
    }
    if(m<=3)for(let mask=0;mask<1<<L.length;mask++)check(L.map((_,e)=>e).filter(e=>mask>>e&1),null,true);
    else for(let t=0;t<512;t++)check(L.map((_,e)=>e).filter(()=>rnd()>>>28<(t%15)+1),null,t<32);
    const loops=m<=3?1<<K:512;
    for(let t=0;t<loops;t++){
      const T=Array.from({length:K},(_,v)=>v).filter(v=>m<=3?t>>v&1:(rnd()>>>28)<(t%15)+1),s=new Set(T);
      check(L.map((_,e)=>e).filter(e=>L[e].every(v=>s.has(v))),T,m<=3);
    }
    const full=check(L.map((_,e)=>e),Array.from({length:K},(_,v)=>v),false),degrees=Array(K).fill(0);for(const e of L)for(const v of e)degrees[v]++;
    const odd=degrees.filter(d=>d%2===1).length;
    ck(16*full===m*(m-3)*K+4*odd,"closed formula");
    result.dimensions.push({m,K,edges:L.length,full_min:full,odd_vertices:odd,uniform_quarter_load:m-1});
  }
  return result;
}
console.log(JSON.stringify(replay(),null,2));
