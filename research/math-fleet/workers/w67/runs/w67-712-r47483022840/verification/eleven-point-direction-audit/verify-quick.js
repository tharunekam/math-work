
function pop(value){let count=0;for(;value;value&=value-1)count++;return count;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
function sizes(n){const count=new Uint8Array(1<<n);for(let mask=1;mask<count.length;mask++)count[mask]=1+count[mask&(mask-1)];return count;}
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



function maximumDecision(n,ordinary,threshold){
 const size=1<<n,full=size-1,pc=new Uint8Array(size);for(let m=1;m<size;m++)pc[m]=pc[m&(m-1)]+1;
 const best=[],domain=[],f=Array.from(pc, d=>d*(d-1)/2);
 for(let i=0;i<n;i++){
   const link=Array(n).fill(0);
   for(const t of ordinary)if(t&(1<<i)){const a=t^(1<<i),x=31-Math.clz32(a&-a),y=31-Math.clz32(a^(a&-a));link[x]|=1<<y;link[y]|=1<<x;}
   const b=new Uint16Array(size);
   for(let m=1;m<size;m++){const v=m&-m,k=31-Math.clz32(v),rest=m^v,t=rest&~link[k],a=b[rest],c=v|b[t];b[m]=pc[a]>=pc[c]?a:c;}
   best.push(b);domain.push(full^(1<<i));
 }
 let nodes=0;
 function rec(){
   nodes++;const rows=domain.map((d,i)=>best[i][d]);let total=rows.reduce((s,m)=>s+f[m],0);
   if(total<threshold)return false;
   let chosen=null;const conflicts=[];
   for(let i=0;i<n;i++)for(let j=0;j<i;j++)if((rows[i]>>j&1)&&(rows[j]>>i&1)){
     const a=f[rows[i]]-f[best[i][domain[i]^(1<<j)]],b=f[rows[j]]-f[best[j][domain[j]^(1<<i)]];
     conflicts.push([Math.min(a,b),i,j]);
     if(!chosen||Math.min(a,b)>chosen[0]||(Math.min(a,b)===chosen[0]&&a+b>chosen[1]))chosen=[Math.min(a,b),a+b,i,j];
   }
   if(!chosen)return true;
   conflicts.sort((x,y)=>y[0]-x[0]);let used=0;
   for(const [loss,i,j] of conflicts){const mask=(1<<i)|(1<<j);if(!(used&mask)){used|=mask;total-=loss;}}
   if(total<threshold)return false;
   const [,,i,j]=chosen;domain[i]^=1<<j;const first=rec();domain[i]^=1<<j;if(first)return true;
   domain[j]^=1<<i;const last=rec();domain[j]^=1<<i;return last;
 }
 return {possible:rec(),nodes};
}

const fs=require('node:fs'),assert=require('node:assert/strict');
const words=fs.readFileSync(__dirname+'/E100-broad.txt','utf8').trim().split(/\s+/),quick=JSON.parse(fs.readFileSync(__dirname+'/quick-E100.json','utf8'));
const seen=[],checks=[],nodes=[];for(const [i,w] of words.entries()){
 const g=decodeWord(w,11),r=maximumDecision(11,g,59);nodes.push(r.nodes);
 if(r.possible){seen.push(i);const exact=domainRows(11,g,6,()=>{});assert.equal(exact.assignments,0);checks.push([i,exact.nodes]);}
}
assert.deepEqual(nodes,quick.nodes);assert.deepEqual(seen,quick.positiveIndices);assert.deepEqual(checks,quick.exactTestOnPositive);console.log(JSON.stringify({parents:words.length,support:seen.length,exactSix:0}));
