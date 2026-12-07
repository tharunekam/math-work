
function pop(value){let count=0;for(;value;value&=value-1)count++;return count;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
function sizes(n){const count=new Uint8Array(1<<n);for(let mask=1;mask<count.length;mask++)count[mask]=1+count[mask&(mask-1)];return count;}
function boundedRows(n,ordinary,holeCount,record){
  const full=(1<<n)-1,count=sizes(n),missing=n*(n-1)*(n-2)/6-ordinary.length-holeCount;
  const domains=[],maxima=[];
  for(let vertex=0;vertex<n;vertex++){
    const conflicts=ordinary.filter(t=>t&(1<<vertex)).map(t=>t^(1<<vertex));
    const options=[],maximum=new Uint8Array(1<<n);
    for(let mask=0;mask<=full;mask++){
      if(!(mask&(1<<vertex))&&conflicts.every(pair=>(mask&pair)!==pair)){
        const forks=count[mask]*(count[mask]-1)/2;
        options.push({mask,forks});maximum[mask]=forks;
      }else{
        for(let bits=mask;bits;bits&=bits-1)maximum[mask]=Math.max(maximum[mask],maximum[mask^(bits&-bits)]);
      }
    }
    options.sort((a,b)=>b.forks-a.forks);
    domains.push(options);maxima.push(maximum);
  }
  const row=Array(n).fill(0),allowed=Array.from({length:n},(_,i)=>full^(1<<i));
  let nodes=0,assignments=0;
  function visit(undecided,forks){
    nodes++;
    if(!undecided){if(forks===missing){assignments++;record(row.slice());}return;}
    let cap=forks;
    for(let bits=undecided;bits;bits&=bits-1){const i=31-Math.clz32(bits&-bits);cap+=maxima[i][allowed[i]];}
    if(cap<missing)return;
    let vertex=-1,best=10000,ownFloor=0;
    for(let bits=undecided;bits;bits&=bits-1){
      const i=31-Math.clz32(bits&-bits),floor=missing-cap+maxima[i][allowed[i]];
      let compatible=0;
      for(const option of domains[i]){
        if(option.forks<floor)break;
        if(!(option.mask&~allowed[i])&&++compatible>=best)break;
      }
      if(compatible<best){vertex=i;best=compatible;ownFloor=floor;}
    }
    const rest=undecided^(1<<vertex);
    for(const option of domains[vertex]){
      if(option.forks<ownFloor)break;
      if(option.mask&~allowed[vertex])continue;
      row[vertex]=option.mask;const changed=[];
      for(let bits=option.mask&rest;bits;bits&=bits-1){
        const i=31-Math.clz32(bits&-bits);
        if(allowed[i]&(1<<vertex)){allowed[i]^=1<<vertex;changed.push(i);}
      }
      visit(rest,forks+option.forks);
      for(const i of changed)allowed[i]|=1<<vertex;
    }
  }
  visit(full,0);return {nodes,assignments};
}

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
function extend(table,ordinary,rows,oldHoles,target,newHoles,degreeCheck,record,stats){
  const {n,pairs,full,low,high,byLow,byHigh,allLow,allHigh,count}=table;
  const triangleMasks=ordinary.map(t=>[low[t],high[t]]);
  const incomingLow=new Int32Array(full+1),incomingHigh=new Int32Array(full+1),incomingForks=new Int16Array(full+1);
  for(let mask=1;mask<=full;mask++){
    const bit=mask&-mask,v=31-Math.clz32(bit),rest=mask^bit;
    incomingForks[mask]=incomingForks[rest]+count[rows[v]];
    incomingLow[mask]=incomingLow[rest]|(low[rows[v]|bit]&byLow[v]);
    incomingHigh[mask]=incomingHigh[rest]|(high[rows[v]|bit]&byHigh[v]);
  }
  const newForks=pairs.length-(target-ordinary.length)-newHoles;
  for(let outgoing=0;outgoing<=full;outgoing++){
    const left=full^outgoing,k=count[outgoing],star=k*(k-1)/2;
    if(star>newForks)continue;
    for(let incoming=left;;incoming=(incoming-1)&left){
      if(star+incomingForks[incoming]===newForks){
        stats.forkChoices++;
        const linkL=allLow&~(low[outgoing]|incomingLow[incoming]),linkH=allHigh&~(high[outgoing]|incomingHigh[incoming]);
        let hitL=linkL,hitH=linkH,hasTriangle=false;
        for(const [a,b]of triangleMasks){
          if((linkL&a)!==a||(linkH&b)!==b)continue;
          hasTriangle=true;
          if(newHoles===0){hitL=0;hitH=0;break;}
          hitL&=a;hitH&=b;if(!(hitL||hitH))break;
        }
        function accept(l,h,holePair){
          stats.k4Free++;
          if(degreeCheck&&!degreeCheck(l,h,holePair))return;
          stats.degreeCompatible++;
          const childRows=rows.map((r,i)=>r|((incoming&(1<<i))?(1<<n):0)).concat([outgoing]);
          const child=ordinary.concat(pairs.flatMap((pair,i)=>(i<26?l&(1<<i):h&(1<<(i-26)))?[pair|(1<<n)]:[]));
          if(child.length!==target)throw Error("edge count");
          record({ordinary:child,rows:childRows,holes:holePair?oldHoles.concat([holePair|(1<<n)]):oldHoles.slice()});
        }
        if(newHoles===0){
          if(!hasTriangle)accept(linkL,linkH,0);
        }else{
          if(newHoles!==1)throw Error("unsupported new hole count");
          for(let bits=hitL;bits;bits&=bits-1){const bit=bits&-bits;accept(linkL^bit,linkH,pairs[31-Math.clz32(bit)]);}
          for(let bits=hitH;bits;bits&=bits-1){const bit=bits&-bits;accept(linkL,linkH^bit,pairs[26+31-Math.clz32(bit)]);}
        }
      }
      if(!incoming)break;
    }
  }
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
function independentAttach(n,ordinary,rows,extraOrdinary,extraHoles){
  const limit=1<<n,full=limit-1,W=Math.ceil(ordinary.length/32);
  const pairs=[],triangles=ordinary.map(t=>[]);
  const index=Array.from({length:n},()=>Array(n));
  for(let u=0;u<n;u++)for(let v=0;v<u;v++){index[u][v]=index[v][u]=pairs.length;pairs.push([u,v]);}
  const cover=pairs.map(()=>new Int32Array(W)),universe=new Int32Array(W);
  ordinary.forEach((m,t)=>{
    universe[t>>5]|=1<<(t&31);
    for(const [p,[u,v]] of pairs.entries())if((m>>u&1)&&(m>>v&1)){cover[p][t>>5]|=1<<(t&31);triangles[t].push(p);}
  });
  const incomingCosts=new Int16Array(limit),outCosts=new Int16Array(limit),count=new Uint8Array(limit);
  const inCover=new Int32Array(limit*W),outCover=new Int32Array(limit*W),sourceCover=Array.from({length:n},()=>new Int32Array(W));
  const costs=rows.map((m,u)=>{
    let value=0;
    for(let v=0;v<n;v++)if(m>>v&1){value++;for(let k=0;k<W;k++)sourceCover[u][k]|=cover[index[u][v]][k];}
    return value;
  });
  for(let m=1;m<limit;m++){
    const bit=m&-m,u=31-Math.clz32(bit),prev=m-bit;
    count[m]=1+count[prev];outCosts[m]=count[m]*(count[m]-1)/2;incomingCosts[m]=incomingCosts[prev]+costs[u];
    for(let k=0;k<W;k++){
      inCover[m*W+k]=inCover[prev*W+k]|sourceCover[u][k];
      let cc=outCover[prev*W+k];
      for(let bits=prev;bits;bits&=bits-1)cc|=cover[index[u][31-Math.clz32(bits&-bits)]][k];
      outCover[m*W+k]=cc;
    }
  }
  const want=pairs.length-extraOrdinary-extraHoles;let eligible=0,legal=0;
  const missing=new Int32Array(W);
  for(let inc=0;inc<limit;inc++)for(let out=full^inc;;out=(out-1)&(full^inc)){
    if(incomingCosts[inc]+outCosts[out]===want){
      eligible++;let t=-1;
      for(let k=0;k<W;k++){
        missing[k]=universe[k]&~(inCover[inc*W+k]|outCover[out*W+k]);
        if(t<0&&missing[k])t=32*k+31-Math.clz32(missing[k]&-missing[k]);
      }
      if(t<0)legal+=extraHoles===0?1:pairs.length-want;
      else if(extraHoles===1){
        for(const p of triangles[t]){
          let covers=true;
          for(let k=0;k<W;k++)if(missing[k]&~cover[p][k]){covers=false;break;}
          if(covers)legal++;
        }
      }
    }
    if(!out)break;
  }
  return {eligible,legal};
}

function replay(words,independent){
  const table=tables(11),rowsAll=[],records=[];
  for(const [index,word] of words.trim().split(/\s+/).entries()){
    const edges=decodeWord(word,11);
    if(edges.length!==99)throw Error("wrong number of ordinary edges");
    let eligible=0,legal=0;
    const backend=independent?domainRows:conflictRows;
    const walk=backend(11,edges,5,rows=>{
      const h=missingHoles(11,edges,rows);
      if(h.length!==5)throw Error("wrong parent hole count");
      rowsAll.push([index,...rows].join("\t"));
      if(independent){
        const stats={forkChoices:0,k4Free:0,degreeCompatible:0};
        extend(table,edges,rows,h,129,0,null,()=>{},stats);
        eligible+=stats.forkChoices;legal+=stats.k4Free;
      }else{
        const r=independentAttach(11,edges,rows,30,0);
        eligible+=r.eligible;legal+=r.legal;
      }
    });
    if(legal!==0)throw Error("legal E129/H5 extension");
    records.push([walk.assignments,walk.nodes,eligible,legal]);
  }
  return {rowsAll,records};
}
if(typeof module!=="undefined"){
  module.exports={replay};
  if(require.main===module){
    const read=name=>require("node:fs").readFileSync(require("node:path").join(__dirname,name),"utf8");
    const assert=require("node:assert/strict"),words=read("E99-H5.txt"),rows=read("all-parent-rows.tsv").trim().split(/\n/).sort();
    for(const independent of process.argv.includes("--primary")?[false]:[false,true]){
      const r=replay(words,independent);
      assert.deepEqual(r.records,JSON.parse(read(independent?"independent-per-parent.json":"primary-per-parent.json")));
      assert.deepEqual(r.rowsAll.sort(),rows);
      console.log(JSON.stringify({method:independent?"domain propagation and ordinary-link test":"arc-conflict partition and triangle-cover test",
        parents:r.records.length,orientations:r.rowsAll.length,eligible:r.records.reduce((s,x)=>s+x[2],0),legal:0}));
    }
  }
}
