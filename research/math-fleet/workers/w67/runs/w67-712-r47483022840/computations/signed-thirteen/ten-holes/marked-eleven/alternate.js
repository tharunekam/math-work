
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
function missingHoles(n,ordinary,rows){
  const set=new Set(ordinary),holes=[];
  for(let mask=0;mask<(1<<n);mask++)if(pop(mask)===3){
    let forks=0;for(let bits=mask;bits;bits&=bits-1){
      const bit=bits&-bits,v=31-Math.clz32(bit),other=mask^bit;if((rows[v]&other)===other)forks++;
    }
    if(forks>1||(forks&&set.has(mask)))throw Error("invalid ordinary orientation");
    if(!forks&&!set.has(mask))holes.push(mask);
  }
  return holes;
}
function decodeWord(word,n) {
  let position=0;const old=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
    if(word[position++]==="1")old.push((1<<i)|(1<<j)|(1<<k));
  }
  if(position!==word.length)throw Error("word length");
  const set=new Set(old);
  for(let t=0;t<(1<<n);t++)if(pop(t)===4&&vertices(t).every(i=>set.has(t^(1<<i))))throw Error("old tetrahedron");
  return old;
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

function conflictRows(n,ordinary,h,record){
  const full=(1<<n)-1, required=n*(n-1)*(n-2)/6-ordinary.length-h;
  const base=[],allowed=[],forced=[],selected=[],weights=[];
  for(let u=0;u<n;u++){
    let options=[],clashes=ordinary.filter(t=>t&(1<<u)).map(t=>t^(1<<u));
    for(let mask=0;mask<=full;mask++)if(!(mask&(1<<u))&&clashes.every(p=>(p&mask)!==p)){
      const d=pop(mask);options.push([mask,d*(d-1)/2]);
    }
    options.sort((a,b)=>b[1]-a[1]);base.push(options);allowed[u]=full^(1<<u);forced[u]=0;
  }
  let nodes=0,assignments=0;
  function visit(){
    nodes++;let cap=0;const opt=[],cost=[];
    for(let u=0;u<n;u++){
      const q=base[u].filter(([m])=>!(m&~allowed[u])&&(m&forced[u])===forced[u]);
      if(!q.length)return;opt[u]=q;selected[u]=q[0][0];weights[u]=q[0][1];cap+=weights[u];
      cost[u]=[];
      for(let b=selected[u];b;b&=b-1){
        const bit=b&-b,v=31-Math.clz32(bit),other=q.find(([m])=>!(m&bit));
        cost[u][v]=other?weights[u]-other[1]:1000;
      }
    }
    if(cap<required)return;
    let best=-1,p=-1,q=-1;
    const conflicts=[];
    for(let u=0;u<n;u++)for(let v=0;v<u;v++)if((selected[u]&(1<<v))&&(selected[v]&(1<<u))){
      let a=cost[u][v],b=cost[v][u];conflicts.push([Math.min(a,b),u,v]);
      let score=256*Math.min(a,b)+Math.max(a,b);
      if(score>best){best=score;p=a>=b?u:v;q=a>=b?v:u;}
    }
    if(p>=0){
      let used=0,loss=0;conflicts.sort((a,b)=>b[0]-a[0]);
      for(const [d,u,v] of conflicts){const both=(1<<u)|(1<<v);if(!(used&both)){used|=both;loss+=d;}}
      if(cap-loss<required)return;
      const pv=1<<q,qu=1<<p;
      if(!(forced[p]&pv)){allowed[p]^=pv;visit();allowed[p]^=pv;}
      if(!(forced[q]&qu)){const f=forced[p];forced[p]|=pv;allowed[q]^=qu;visit();allowed[q]^=qu;forced[p]=f;}
      return;
    }
    let u=-1,min=Infinity,choices;
    for(let i=0;i<n;i++){
      if(allowed[i]===forced[i])continue;
      const possible=opt[i].filter(x=>x[1]+cap-weights[i]>=required);
      if(possible.length<min){u=i;min=possible.length;choices=possible;}
    }
    if(u<0){if(cap===required){assignments++;record(selected.slice());}return;}
    const prevA=allowed[u],prevF=forced[u];
    for(const [mask] of choices){
      let reverse=false;for(let b=mask;b;b&=b-1){let v=31-Math.clz32(b&-b);if(forced[v]&(1<<u)){reverse=true;break;}}
      if(reverse)continue;
      forced[u]=allowed[u]=mask;let changed=[];
      for(let b=mask;b;b&=b-1){let v=31-Math.clz32(b&-b);if(allowed[v]&(1<<u)){allowed[v]^=1<<u;changed.push(v);}}
      visit();for(const v of changed)allowed[v]^=1<<u;
    }
    forced[u]=prevF;allowed[u]=prevA;
  }
  visit();return {nodes,assignments};
}
function domainRows(n,ordinary,h,record){
  const threshold=n*(n-1)*(n-2)/6-ordinary.length-h;
  const full=(1<<n)-1,domains=[],forks=new Uint8Array(1<<n);
  for(let m=0;m<=full;m++){const d=pop(m);forks[m]=d*(d-1)/2;}
  for(let i=0;i<n;i++){
    const pairs=ordinary.filter(t=>t&(1<<i)).map(t=>t^(1<<i)),row=[];
    for(let m=0;m<=full;m++)if(!(m&(1<<i))&&pairs.every(p=>(m&p)!==p))row.push(m);
    row.sort((a,b)=>forks[b]-forks[a]);domains.push(row);
  }
  let nodes=0,assignments=0;
  function rec(d){
    nodes++;let changed;
    do{
      changed=false;const best=d.map(r=>forks[r[0]]),cap=best.reduce((a,b)=>a+b,0);
      if(cap<threshold)return;
      const no=d.map((row,i)=>Array.from({length:n},(_,j)=>{
        const m=row.find(m=>!(m&(1<<j)));
        return m===undefined? -1000:forks[m];
      }));
      const next=[];
      for(let i=0;i<n;i++){
        const r=[];
        for(const m of d[i]){
          let v=cap-best[i]+forks[m];
          if(v<threshold)break;
          for(let b=m;b;b&=b-1){let j=31-Math.clz32(b&-b);v-=best[j]-no[j][i];}
          if(v>=threshold)r.push(m);
        }
        if(!r.length)return;
        if(r.length<d[i].length)changed=true;
        next[i]=r;
      }
      d=next;
    }while(changed);
    let i=-1,small=Infinity;
    for(let j=0;j<n;j++)if(d[j].length>1&&d[j].length<small){small=d[j].length;i=j;}
    if(i<0){const rows=d.map(x=>x[0]);if(rows.reduce((s,m)=>s+forks[m],0)===threshold){assignments++;record(rows);}return;}
    for(const m of d[i]){const next=d.slice();next[i]=[m];rec(next);}
  }
  rec(domains);return {nodes,assignments};
}



function signedMark(old,degrees){
 // The new point carries the unique -1 coefficient. Seven old points
 // carry +1 and the other three carry 0. Their total special weight is two.
 const newS=24-degrees[10];
 if(newS<0||newS>2)return false;
 let required=0,available=0;
 for(let i=0;i<10;i++){
   const r=degrees[i];if(r<23||r>26)return false;
   if(r===26)required++;
   if(r>=24)available++;
 }
 return required<=7&&available>=7;
}
function marked99(words,E,H) {
 const {full,count,pairs,low,high,byLow,byHigh,allLow,allHigh}=tables(10),ends=pairs.map(vertices),n=10;
 const seen=new Map(),stats={parents:0,rows:0,rowCalls:0,matching:0,preDegree:0,marked:0,legal:0},per=[];
 const newH=6-H,newE=99-E,newF=45-newE-newH;
 for(const word of words){const old=decodeWord(word,10),delta=[0,0,0,0],tri=old.map(m=>[low[m],high[m]]);if(old.length!==E)throw Error("edge input");
   const orient=conflictRows(10,old,H,rows=>{
    const holes=missingHoles(10,old,rows),r0=Array(n).fill(0);
    for(const t of old)for(const j of vertices(t))r0[j]++;
    for(const t of holes)for(const j of vertices(t))r0[j]--;
    const L=new Int32Array(1024),B=new Int32Array(1024),fc=new Uint8Array(1024);
    for(let m=1;m<1024;m++){const bit=m&-m,i=31-Math.clz32(bit),p=m^bit;fc[m]=fc[p]+count[rows[i]];L[m]=L[p]|(low[rows[i]|bit]&byLow[i]);B[m]=B[p]|(high[rows[i]|bit]&byHigh[i]);}
    for(let inc=0;inc<=full;inc++){const remain=full^inc;for(let out=remain;;out=(out-1)&remain){
     if(fc[inc]+count[out]*(count[out]-1)/2===newF){
      delta[0]++;const pl=allLow^(L[inc]|low[out]),ph=allHigh^(B[inc]|high[out]),dd=r0.map((r,j)=>r+pop(pl&byLow[j])+pop(ph&byHigh[j]));
      if(dd.every(x=>x>=23&&x<=26+2*newH)){
       delta[1]++;
const lim=dd.map(d=>Math.min(newH,Math.floor((d-23)/2))),need=dd.map(d=>Math.max(0,Math.ceil((d-26)/2)));
       const upper=lim.reduce((s,x)=>s+x,0),lower=need.reduce((s,x)=>s+x,0);
       if(upper>=2*newH&&lower<=2*newH){
         const demand=need.slice(),ids=[];
         function graph(k){
           if(ids.length===newH){
             delta[2]++;let l=pl,r=ph;for(const id of ids){if(id<26)l^=1<<id;else r^=1<<(id-26);}
             if(tri.some(([m,v])=>(l&m)===m&&(r&v)===v))return;
             delta[3]++;const rr=rows.map((m,j)=>m|((inc>>j&1)<<10)).concat(out);
             const normal=canonicalDirectedH(rr,holes.concat(ids.map(id=>1024|pairs[id])));if(!seen.has(normal.key))seen.set(normal.key,{rows:normal.rows,holes:normal.holes});return;
           }
           for(let j=k;j<pairs.length;j++){const [p,q]=ends[j];if(!demand[p]||!demand[q]||!(j<26?pl&(1<<j):ph&(1<<(j-26))))continue;
             demand[p]--;demand[q]--;ids.push(j);graph(j+1);ids.pop();demand[p]++;demand[q]++;
           }
         }
         function degreeVectors(i,left){
           if(i===10){if(left!==0)return;
             const sorted=dd.map((t,j)=>t-2*demand[j]).sort((a,b)=>b-a);
             const s=sorted.map((v,j)=>25+Number(j<7)-v).concat(24-(newE-newH));
             if(s.every(v=>v>=0)&&s.reduce((u,v)=>u+v,0)===2)graph(0);return;
           }
           for(let x=need[i];x<=Math.min(lim[i],left);x++){demand[i]=x;degreeVectors(i+1,left-x);}
         }
         degreeVectors(0,2*newH);
       }

      }
     }if(!out)break;
    }}
   });
   stats.parents++;stats.rows+=orient.assignments;stats.rowCalls+=orient.nodes;stats.matching+=delta[0];stats.preDegree+=delta[1];stats.marked+=delta[2];stats.legal+=delta[3];
   per.push([orient.assignments,orient.nodes,...delta]);
 }
 return {stats,per,roster:Array.from(seen.values())};
}

module.exports={marked99};
