function pop(value){let count=0;for(;value;value&=value-1)count++;return count;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
function sizes(n){const count=new Uint8Array(1<<n);for(let mask=1;mask<count.length;mask++)count[mask]=1+count[mask&(mask-1)];return count;}
function tables(n){
  const pairs=[],full=(1<<n)-1;
  for(let m=0;m<=full;m++)if(pop(m)===2)pairs.push(m);
  const low=new Int32Array(full+1),high=new Int32Array(full+1);
  for(let mask=0;mask<=full;mask++)for(let i=0;i<pairs.length;i++)if((mask&pairs[i])===pairs[i]){
    if(i<26)low[mask]|=1<<i;else high[mask]|=1<<(i-26);
  }
  const byLow=Array.from({length:n},(_,i)=>low[full]^low[full^(1<<i)]);
  const byHigh=Array.from({length:n},(_,i)=>high[full]^high[full^(1<<i)]);
  return {n,pairs,full,low,high,byLow,byHigh,allLow:low[full],allHigh:high[full],count:sizes(n)};
}
function canonicalDirectedH(rows,holes){
  const n=rows.length,H=Array.from({length:n},(_,i)=>holes.filter(t=>t&(1<<i)).length), hp=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>holes.filter(t=>(t&(1<<i))&&(t&(1<<j))).length));
  let labels=rows.map((m,i)=>[pop(m),rows.filter(r=>r&(1<<i)).length,H[i]].join(","));
  function rank(s){const keys=[...new Set(s)].sort();const r=new Map(keys.map((x,i)=>[x,i]));return s.map(x=>r.get(x));}
  let colors=rank(labels);
  while(true){
    const next=rank(colors.map((c,i)=>[c,...colors.map((d,j)=>d+"/"+(i===j?3:(rows[i]>>j&1)?1:(rows[j]>>i&1)?2:0)+"/"+hp[i][j]).sort()].join("|")));
    const same=next.every((c,i)=>next.every((d,j)=>(c===d)===(colors[i]===colors[j])));
    colors=next;if(same)break;
  }
  const groups=Array.from({length:Math.max(...colors)+1},(_,c)=>colors.map((x,i)=>x===c?i:-1).filter(i=>i>=0));
  const order=[],map=Array(n);let best=null;
  function emit(){
    order.forEach((u,i)=>map[u]=i);
    const r=order.map(u=>vertices(rows[u]).reduce((a,v)=>a|(1<<map[v]),0));
    const t=holes.map(m=>vertices(m).reduce((a,v)=>a|(1<<map[v]),0)).sort((a,b)=>a-b);
    const z=String.fromCharCode(...r,...t);if(best===null||z<best)best=z;
  }
  function visit(g){if(g===groups.length){emit();return;}
    const q=groups[g];
    function choose(left){if(!left.length){visit(g+1);return;}
      for(const u of left){order.push(u);choose(left.filter(x=>x!==u));order.pop();}}
    choose(q);
  }visit(0);
  const packed=Array.from(best,c=>c.charCodeAt(0));return {key:best,rows:packed.slice(0,n),holes:packed.slice(n)};
}
function ordinaryFromRows(rows,holes){
  const n=rows.length,hs=new Set(holes),old=[];
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
    const t=1<<i|1<<j|1<<k;
    if(!hs.has(t)&&[i,j,k].every(v=>(rows[v]&(t^(1<<v)))!==(t^(1<<v))))old.push(t);
  }return old;
}


function seedsFour(){
 const out=new Map(),rows=Array(4).fill(0),pairs=[];for(let i=0;i<4;i++)for(let j=0;j<i;j++)pairs.push([i,j]);
 function go(k){if(k===6){const o=ordinaryFromRows(rows,[]);if(o.length!==3)return;const c=canonicalDirectedH(rows,[]);out.set(c.key,{rows:c.rows,holes:c.holes});return;}
 const [a,b]=pairs[k];go(k+1);rows[a]|=1<<b;go(k+1);rows[a]^=1<<b;rows[b]|=1<<a;go(k+1);rows[b]^=1<<a;}
 go(0);return Array.from(out.values());
}
function tiltedLayer(input,minimum,exactH=null){
 const n=input[0].rows.length,T=tables(n),{full,count,pairs,low,high,byLow,byHigh,allLow,allHigh}=T;
 const positive=new Map(),stats={parents:0,matching:0,minDegree:0,labels:0,count:0};
 for(const c of input){
   stats.parents++;const old=ordinaryFromRows(c.rows,c.holes),score=old.length-2*c.holes.length;
   const eDeg=Array(n).fill(0);for(const mask of old)for(const i of vertices(mask))eDeg[i]++;
   for(const mask of c.holes)for(const i of vertices(mask))eDeg[i]-=2;
   const triangles=old.map(m=>[low[m],high[m]]),fork=new Uint16Array(full+1),L=new Int32Array(full+1),H=new Int32Array(full+1);
   for(let m=1;m<=full;m++){const bit=m&-m,i=31-Math.clz32(bit),s=m^bit;fork[m]=fork[s]+count[c.rows[i]];L[m]=L[s]|(low[c.rows[i]|bit]&byLow[i]);H[m]=H[s]|(high[c.rows[i]|bit]&byHigh[i]);}
   for(let inc=0;inc<=full;inc++){
     const allowed=full^inc;
     for(let to=allowed;;to=(to-1)&allowed){
       const ff=fork[inc]+count[to]*(count[to]-1)/2,available=n*(n-1)/2-ff,minM=exactH===null?0:exactH-c.holes.length;
       const maxM=Math.min(2-c.holes.length,Math.floor((score+available-minimum)/3),exactH===null?2:minM);
       if(maxM>=minM&&minM>=0){
         const pl=allLow^(L[inc]|low[to]),ph=allHigh^(H[inc]|high[to]);
         const potential=eDeg.map((z,i)=>z+pop(pl&byLow[i])+pop(ph&byHigh[i]));
         let uncovered=null,childRows=null;
         for(let holes=minM;holes<=maxM;holes++){
           stats.matching++;const newD=available-3*holes;if(potential.some(d=>d<newD))continue;stats.minDegree++;
           if(uncovered===null)uncovered=triangles.filter(([a,b])=>(pl&a)===a&&(ph&b)===b).map(([a,b])=>vertices(a).concat(vertices(b).map(i=>i+26)));
           const cap=potential.map(d=>Math.floor((d-newD)/3)),allPairs=()=>vertices(pl).concat(vertices(ph).map(i=>i+26));
           function record(ids){
              const cap2=cap.slice();
              for(const j of ids)for(const i of vertices(pairs[j]))if(--cap2[i]<0)return;
              if(!childRows)childRows=c.rows.map((r,i)=>r|(((inc>>i)&1)<<n)).concat(to);
              stats.labels++;const canonical=canonicalDirectedH(childRows,c.holes.concat(ids.map(id=>pairs[id]|1<<n)));
              if(!positive.has(canonical.key))positive.set(canonical.key,{rows:canonical.rows,holes:canonical.holes});
           }
           if(holes===0){if(!uncovered.length)record([]);}
           else if(holes===1){for(const x of uncovered.length?uncovered[0]:allPairs())if(uncovered.every(t=>t.includes(x)))record([x]);}
           else {const used=new Set();for(const a of uncovered.length?uncovered[0]:allPairs()){
             const missed=uncovered.filter(t=>!t.includes(a));
             for(const b of missed.length?missed[0]:allPairs()){const key=Math.min(a,b)*64+Math.max(a,b);if(a===b||used.has(key)||!missed.every(t=>t.includes(b)))continue;used.add(key);record([a,b]);}
           }}
         }
       }
       if(to===0)break;
     }
   }
 }
 stats.count=positive.size;return {stats,roster:Array.from(positive.values())};
}

module.exports={seedsFour,tiltedLayer};
