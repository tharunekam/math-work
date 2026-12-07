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



function twoLifts(n,input,u,stage) {
 const T=tables(n),{full,pairs,count,low,high,byLow,byHigh,allLow,allHigh}=T,types=new Map(),per=[];
 const ends=pairs.map(vertices),all=Array.from({length:pairs.length},(_,i)=>i);
 for(const c of input){
  const Hnew=stage===1?4-u:u, ordinary=ordinaryFromRows(c.rows,c.holes),newE=stage===1?29-u:31+u;
  if(stage===1&&(n!==10||ordinary.length!==70||c.holes.length!==2))throw Error('parent of first lift');
  if(stage===2&&(n!==11||ordinary.length!==99-u||c.holes.length!==6-u))throw Error('parent of final lift');
  const forks=pairs.length-newE-Hnew,oldDeg=Array(n).fill(0),h=Array(n).fill(0);
  for(const t of ordinary)for(const x of vertices(t))oldDeg[x]++;
  for(const t of c.holes)for(const x of vertices(t))h[x]++;
  const oldR=oldDeg.map((e,i)=>e-h[i]),tri=ordinary.map(m=>[low[m],high[m]]),ret={matching:0,degree:0,marked:0,legal:0};
  const incFork=new Uint16Array(full+1),incL=new Int32Array(full+1),incH=new Int32Array(full+1);
  for(let m=1;m<=full;m++){const b=m&-m,i=31-Math.clz32(b),z=m^b;incFork[m]=incFork[z]+count[c.rows[i]];incL[m]=incL[z]|(low[c.rows[i]|b]&byLow[i]);incH[m]=incH[z]|(high[c.rows[i]|b]&byHigh[i]);}
  function accept(ids,pl,ph,inc,to){
    let a=pl,b=ph;for(const id of ids){if(id<26)a^=1<<id;else b^=1<<(id-26);}
    if(tri.some(([m,k])=>(a&m)===m&&(b&k)===k))return;
    const row=c.rows.map((m,i)=>m|((inc>>i&1)<<n)).concat(to),holes=c.holes.concat(ids.map(id=>pairs[id]|(1<<n)));
    ret.legal++;const cand=canonicalDirectedH(row,holes);if(!types.has(cand.key))types.set(cand.key,{rows:cand.rows,holes:cand.holes});
  }
  for(let inc=0;inc<=full;inc++){
    const avail=full^inc;
    for(let to=avail;;to=(to-1)&avail){if(incFork[inc]+count[to]*(count[to]-1)/2===forks){
     ret.matching++;const pl=allLow^(incL[inc]|low[to]),ph=allHigh^(incH[inc]|high[to]);
     const degree=oldR.map((r,i)=>r+pop(pl&byLow[i])+pop(ph&byHigh[i]));
     if(stage===1){
      // After one deletion every retained signed degree is 31-q, hence in [25,29].
      if(degree.every(d=>d>=25&&d<=29+2*Hnew)){
       ret.degree++;const uncovered=tri.filter(([a,b])=>(a&pl)===a&&(b&ph)===b).map(([a,b])=>vertices(a).concat(vertices(b).map(i=>i+26)));
       const available=()=>vertices(pl).concat(vertices(ph).map(i=>i+26));const checked=new Set();
       function mark(ids){const v=degree.slice(),hh=h.slice();for(const k of ids)for(const i of ends[k]){v[i]-=2;hh[i]++;}
         if(v.some((d,i)=>d<25||d>29||hh[i]>3))return;ret.marked++;accept(ids,pl,ph,inc,to);}
       if(Hnew===1){for(const a of uncovered.length?uncovered[0]:available())if(uncovered.every(z=>z.includes(a)))mark([a]);}
       else {for(const a of uncovered.length?uncovered[0]:available()){const missing=uncovered.filter(z=>!z.includes(a));
        for(const b of missing.length?missing[0]:available()){const key=Math.min(a,b)*64+Math.max(a,b);if(a===b||checked.has(key)||!missing.every(z=>z.includes(b)))continue;checked.add(key);mark([a,b]);}
       }}
      }
     }else{
      const need=degree.map(d=>(d-31)/2);if(need.every((t,i)=>Number.isInteger(t)&&t>=0&&t<=Hnew&&t+h[i]<=3)&&need.reduce((a,b)=>a+b,0)===2*Hnew){
       ret.degree++;const ids=[];
       function choose(last){
        if(ids.length===Hnew){ret.marked++;accept(ids,pl,ph,inc,to);return;}
        for(let k=last;k<pairs.length;k++){const[a,b]=ends[k];if(!(k<26?pl&1<<k:ph&1<<(k-26))||!need[a]||!need[b])continue;
          ids.push(k);need[a]--;need[b]--;choose(k+1);ids.pop();need[a]++;need[b]++;}
       }choose(0);
      }
     }
    }if(!to)break;}
  }per.push(ret);
 }
 return {roster:Array.from(types.values()),per};
}

module.exports={twoLifts};
