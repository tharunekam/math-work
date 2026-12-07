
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

function markedProfiles(child){
  const old=child.ordinary,holes=child.holes,rows=child.rows,n=rows.length;
  const H=Array(n).fill(0),P=Array(n).fill(0),holep=Array.from({length:n},()=>Array(n).fill(0)),qp=Array.from({length:n},()=>Array(n).fill(0));
  for(const [array,weight] of [[old,1],[holes,-1]])for(const t of array){
    const v=vertices(t);for(const i of v){if(weight===1)P[i]++;else H[i]++;}
    for(const i of v)for(const j of v)if(i!==j){qp[i][j]+=weight;if(weight<0)holep[i][j]++;}
  }
  if(H.some(x=>x>2))return [];
  const b=P.map((x,i)=>31+H[i]-x);const out=rows.map(pop);
  function upper(h,k,overlap){
    let upper=Math.min(8,9-h-k+overlap);
    if(h===2)upper=Math.min(upper,6,7-k+overlap);
    if(k===2)upper=Math.min(upper,6,7-h+overlap);
    return upper;
  }
  const possibilities=[];
  for(let u=0;u<n;u++)for(let v=0;v<u;v++){
    const marked=(1<<u)|(1<<v);
    const hh=H.map((x,i)=>x+(marked>>i&1));
    if(hh.some((x,i)=>x>2||(x===2&&out[i]>5)||b[i]>upper(1,x,(marked>>i)&1)))continue;
    let valid=true,forced=0;const forbidden=[],required=[];
    for(let i=0;i<n;i++)for(let j=0;j<i;j++){
      const pair=(1<<i)|(1<<j),isHole=pair===marked;
      const q=qp[i][j]-Number(isHole),limit=upper(hh[i],hh[j],holep[i][j]+Number(isHole));
      if(q>limit)valid=false;
      else if(q===limit&&!isHole)forbidden.push(pair);
    }
    if(!valid)continue;
    for(let i=0;i<n;i++)if(hh[i]===2&&out[i]===5)forced|=1<<i;
    possibilities.push({marked,forbidden,blockedIncoming:forced});
  }
  return possibilities;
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

function finishSingle(child){
  const n=11,table=tables(n),{full,pairs,low,high,byLow,byHigh,count,allLow,allHigh}=table;
  const old=child.ordinary,r=child.rows,h=child.holes,profile=markedProfiles(child);
  const H=Array.from({length:n},(_,i)=>h.filter(t=>t&(1<<i)).length),P=Array.from({length:n},(_,i)=>old.filter(t=>t&(1<<i)).length);
  const expected=P.map((v,i)=>10-(31+H[i]-v));
  const options=new Map(profile.map(x=>[x.marked,x]));
  const inWeight=new Uint8Array(full+1),inL=new Int32Array(full+1),inH=new Int32Array(full+1);
  const outDeg=r.map(pop);
  for(let m=1;m<=full;m++){const b=m&-m,j=31-Math.clz32(b),z=m^b;inWeight[m]=inWeight[z]+outDeg[j];inL[m]=inL[z]|(low[r[j]|b]&byLow[j]);inH[m]=inH[z]|(high[r[j]|b]&byHigh[j]);}
  const q=old.map(t=>[low[t],high[t]]);
  const receipt={forkCompatible:0,degreeCompatible:0,profileCompatible:0,tetrahedronFree:0};const results=[];
  for(let out=0;out<=full;out++){
    const rem=full^out,d=count[out],star=d*(d-1)/2;
    for(let inc=rem;;inc=(inc-1)&rem){
      if(star+inWeight[inc]===22){
        receipt.forkCompatible++;
        const fL=inL[inc]|low[out],fH=inH[inc]|high[out];let mark=0,bad=false;
        for(let i=0;i<n;i++){
          const a=pop(fL&byLow[i])+pop(fH&byHigh[i]);
          if(a===expected[i]-2)mark|=1<<i;else if(a!==expected[i]){bad=true;break;}
        }
        if(!bad&&count[mark]===2){
          receipt.degreeCompatible++;const p=options.get(mark),mL=low[mark],mH=high[mark];
          if(p&&!(inc&p.blockedIncoming)&&!(mL&fL)&&!(mH&fH)){
            const l=allLow&~(fL|mL),h=allHigh&~(fH|mH);
            if(p.forbidden.every(e=>!(low[e]&l)&&!(high[e]&h))){
              receipt.profileCompatible++;
              if(q.every(([a,b])=>(l&a)!==a||(h&b)!==b)){
                receipt.tetrahedronFree++;
                results.push({rows:r.map((v,i)=>v|((inc>>i&1)<<n)).concat(out),holes:child.holes.concat(mark|(1<<n))});
              }
            }
          }
        }
      }
      if(!inc)break;
    }
  }
  return {receipt,results};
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


function capQ(h){return [4,5,6,7,8,6,7][h];}
function eligible130(c,u){
 const n=11,h=Array(n).fill(0),p=Array(n).fill(0);
 for(const m of c.holes)for(const a of vertices(m))h[a]++;
 for(const m of c.ordinary)for(const a of vertices(m))p[a]++;
 const b=p.map((e,i)=>31+h[i]-e);
 if(!b.includes(7))throw Error("marked q7 disappeared");
 return h.every((d,i)=>d<=3&&d+u<=6&&b[i]<=capQ(6-u-d)&&b[i]>=-Math.min(u,3-d));
}

function admissibleLastSingle(c){
 const n=11,p=Array(n).fill(0),h=Array(n).fill(0),q=Array.from({length:n},()=>Array(n).fill(0)),overlap=Array.from({length:n},()=>Array(n).fill(0));
 for(const [triples,sgn] of [[c.ordinary,1],[c.holes,-1]])for(const mask of triples){
   const v=vertices(mask);for(const x of v){if(sgn===1)p[x]++;else h[x]++;for(const y of v)if(y!==x){q[x][y]+=sgn;if(sgn<0)overlap[x][y]++;}}
 }
 const b=p.map((d,i)=>31+h[i]-d);if(!b.includes(7))throw Error("marked high pair lost");
 function cap(a,d,common){
   let limit=Math.min(7,capQ(6-a-d+common));
   if(a!==1||d!==1||common!==0)limit=Math.min(limit,6);
   if(a===3)limit=Math.min(limit,7-d+common);
   if(d===3)limit=Math.min(limit,7-a+common);
   return limit;
 }
 for(let first=0;first<n;first++)for(let second=0;second<first;second++){
  const m=h.map((_,i)=>Number(i===first||i===second)),g=h.map((v,i)=>v+m[i]);
  if(g.some((v,i)=>v>3||b[i]>cap(1,v,m[i])||b[i]<-m[i]))continue;
  const possible=Array(n).fill(0),sumCap=Array(n).fill(0),high=Array(n).fill(0);let valid=true;
  for(let i=0;i<n&&valid;i++)for(let j=0;j<i;j++){
    const hole=m[i]*m[j],cmax=cap(g[i],g[j],overlap[i][j]+hole);
    if(q[i][j]-hole>cmax){valid=false;break;}
    const couldBeOrd=!hole&&q[i][j]+1<=cmax, upper=hole?q[i][j]-1:Math.min(cmax,q[i][j]+1);
    possible[i]+=couldBeOrd;possible[j]+=couldBeOrd;sumCap[i]+=upper;sumCap[j]+=upper;
    if(upper===7){high[i]++;high[j]++;}
  }
  if(!valid)continue;
  if(b.some((v,i)=>possible[i]<v+m[i]||sumCap[i]+v<62||(pop(c.rows[i])===6&&high[i]+(v===7)<2)))continue;
  return true;
 }
 return false;
}

function restoreFirst130(words,u){
 const n=10,base=tables(10),e=99-u,addH=2-u;
 const seen=new Map(),recs=[],tot={parents:0,orientations:0,nodes:0,eligible:0,legal:0,compatible:0};
 for(const [id,word]of words.entries()){
  const old=decodeWord(word,10);
  if(old.length!==73)throw Error("E73 input");
  let eligible=0,legal=0,kept=0;
  const rr=conflictRows(10,old,4,rows=>{
   const H=missingHoles(10,old,rows);if(H.length!==4)throw Error("bad holes");
   const q=independentAttach(n,old,rows,e-73,addH);eligible+=q.eligible;
   if(!q.legal)return;
   const s={forkChoices:0,k4Free:0,degreeCompatible:0};
   extend(base,old,rows,H,e,addH,null,c=>{
    legal++;if(!eligible130(c,u)||!admissibleLastSingle(c))return;kept++;
    const v=canonicalDirectedH(c.rows,c.holes);
    if(!seen.has(v.key))seen.set(v.key,{rows:v.rows,holes:v.holes});
   },s);
   if(s.forkChoices!==q.eligible||s.k4Free!==q.legal)throw Error("first disagreement");
  });
  recs.push([rr.assignments,rr.nodes,eligible,legal,kept]);tot.parents++;tot.orientations+=rr.assignments;tot.nodes+=rr.nodes;tot.eligible+=eligible;tot.legal+=legal;tot.compatible+=kept;
 }
 return {tot,recs,roster:Array.from(seen.values())};
}
function final130(parent,u){
 const n=11,T=tables(11),{full,pairs,count,low,high,allLow,allHigh,byLow,byHigh}=T,old=ordinaryFromRows(parent.rows,parent.holes),cols=parent.rows;
 if(old.length!==99-u||parent.holes.length!==6-u)throw Error("invalid intermediate template");
 const h=Array(n).fill(0),p=Array(n).fill(0);
 for(const a of old)for(const i of vertices(a))p[i]++;
 for(const a of parent.holes)for(const i of vertices(a))h[i]++;
 const b=p.map((z,i)=>31+h[i]-z),fTarget=55-(31+u)-u;
 if(!b.includes(7))throw Error("not marked");
 const constraints=old.map(m=>[low[m],high[m]]),I=new Uint8Array(full+1),IL=new Int32Array(full+1),IH=new Int32Array(full+1);
 for(let m=1;m<=full;m++){const bit=m&-m,j=31-Math.clz32(bit),z=m^bit;I[m]=I[z]+pop(cols[j]);IL[m]=IL[z]|(low[cols[j]|bit]&byLow[j]);IH[m]=IH[z]|(high[cols[j]|bit]&byHigh[j]);}
 const stats={eligible:0,degreeCompatible:0,holeGraphs:0,k4Free:0},witness=[];
 for(let out=0;out<=full;out++){
  const avail=full^out,d=count[out],k=d*(d-1)/2;
  for(let inc=avail;;inc=(inc-1)&avail){
   if(k+I[inc]===fTarget){
    stats.eligible++;const fl=IL[inc]|low[out],fh=IH[inc]|high[out],ones=[],twos=[];let works=true;
    for(let j=0;j<n;j++){const z=10-b[j]-pop(fl&byLow[j])-pop(fh&byHigh[j]),m=z/2;
     if(z<0||z%2||m>u||h[j]+m>3){works=false;break;}
     if(m===1)ones.push(1<<j);else if(m===2)twos.push(1<<j);
    }
    if(works&&ones.length+2*twos.length===2*u){
     stats.degreeCompatible++;
     const opts=[];
     if(u===1&&ones.length===2)opts.push([ones[0]|ones[1]]);
     if(u===2&&twos.length===1&&ones.length===2)opts.push([twos[0]|ones[0],twos[0]|ones[1]]);
     if(u===2&&ones.length===4)for(let j=1;j<4;j++){const other=ones.filter((_,i)=>i!==0&&i!==j);opts.push([ones[0]|ones[j],other[0]|other[1]]);}
     for(const removed of opts){
      let l=allLow&~fl,g=allHigh&~fh;
      if(removed.some(m=>(fl&low[m])||(fh&high[m])))continue;
      for(const m of removed){l&=~low[m];g&=~high[m];}
      stats.holeGraphs++;
      if(constraints.some(([x,y])=>(l&x)===x&&(g&y)===y))continue;
      stats.k4Free++;witness.push({rows:cols.map((m,j)=>m|(((inc>>j)&1)<<n)).concat(out),holes:parent.holes.concat(removed.map(m=>m|(1<<n)))});
     }
    }
   }
   if(!inc)break;
  }
 }
 return {stats,witness};
}
if(typeof module!=="undefined")module.exports={restoreFirst130,final130};
