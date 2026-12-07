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




function independentFirst(parents,u){
 const {full,count,pairs,low,high,byLow,byHigh}=tables(10),n=10,allParents=new Map(),recs=[];
 for(const c of parents){
   const ordinary=ordinaryFromRows(c.rows,c.holes),H=c.holes.map(vertices),oldR=Array(n).fill(0),incid=Array(n).fill(0);
   if(ordinary.length!==70||H.length!==2)throw Error('invalid root');
   for(const m of ordinary)for(const v of vertices(m))oldR[v]++;for(const h of H)for(const v of h){oldR[v]--;incid[v]++;}
   const L=new Int32Array(full+1),Hi=new Int32Array(full+1),weight=new Uint8Array(full+1);
   for(let s=1;s<=full;s++){const b=s&-s,i=31-Math.clz32(b),p=s^b;weight[s]=weight[p]+count[c.rows[i]];L[s]=L[p]|(byLow[i]&low[b|c.rows[i]]);Hi[s]=Hi[p]|(byHigh[i]&high[b|c.rows[i]]);}
   const newH=4-u,add=29-u,marks={matching:0,legal:0};const oldPairs=ordinary.map(m=>[low[m],high[m]]);
   for(let to=0;to<=full;to++){const left=full^to;for(let inc=left;;inc=(inc-1)&left){
     if(weight[inc]+count[to]*(count[to]-1)/2===45-add-newH){
       marks.matching++;const noneL=L[inc]|low[to],noneH=Hi[inc]|high[to];
       const signed=oldR.map((r,j)=>r+9-pop(noneL&byLow[j])-pop(noneH&byHigh[j]));
       if(signed.every(v=>v>=25&&v<=29+2*newH)){
         const possible=pairs.map((pair,i)=>({pair,i,ends:vertices(pair)})).filter(t=>t.ends.every(j=>signed[j]>=27&&incid[j]<3)&&!(t.i<26?noneL&1<<t.i:noneH&1<<(t.i-26)));
         function test(v){
           const s=signed.slice(),h=incid.slice();let excludedL=noneL,excludedH=noneH;
           for(const t of v){if(t.i<26)excludedL|=1<<t.i;else excludedH|=1<<(t.i-26);for(const j of t.ends){s[j]-=2;h[j]++;}}
           if(s.some((d,i)=>d<25||d>29||h[i]>3)||oldPairs.some(([a,b])=>!(a&excludedL)&&!(b&excludedH)))return;
           marks.legal++;const row=c.rows.map((m,j)=>m|((inc>>j&1)<<10)).concat(to);
           const lab=canonicalDirectedH(row,c.holes.concat(v.map(t=>1024|t.pair)));if(!allParents.has(lab.key))allParents.set(lab.key,{rows:lab.rows,holes:lab.holes});
         }
         for(let a=0;a<possible.length;a++)if(newH===1)test([possible[a]]);else for(let b=0;b<a;b++)test([possible[a],possible[b]]);
       }
     }if(!inc)break;
   }}
   recs.push(marks);
 }
 return {roster:Array.from(allParents.values()),recs};
}

module.exports={independentFirst};
