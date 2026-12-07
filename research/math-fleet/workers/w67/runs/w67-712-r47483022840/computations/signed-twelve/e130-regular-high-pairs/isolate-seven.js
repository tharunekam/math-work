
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
 if(!b.includes(8))throw Error("marked q8 disappeared");
 return h.every((d,i)=>d<=3&&d+u<=6&&b[i]<=capQ(6-u-d)&&b[i]>=-Math.min(u,3-d));
}

function isolateSeven(words){
 const oldTable=tables(10),last=tables(11),unique=new Map(),first=[],lastRec=[],pos=[],sum={parents:0,orientations:0,nodes:0,eligibleFirst:0,legalFirst:0,keptFirst:0,types:0,eligibleLast:0,legalLast:0,signedRegular:0};
 for(const word of words){
  const old=decodeWord(word,10),sub={eligible:0,legal:0,kept:0};if(old.length!==75)throw Error("E75 expected");
  const rr=conflictRows(10,old,6,r=>{
   const h=missingHoles(10,old,r),pri=independentAttach(10,old,r,24,0);if(h.length!==6)throw Error("H6");
   sub.eligible+=pri.eligible;if(!pri.legal)return;
   const st={forkChoices:0,k4Free:0,degreeCompatible:0};extend(oldTable,old,r,h,99,0,null,c=>{
    sub.legal++;
    const n=11,P=Array(n).fill(0),H=Array(n).fill(0),hp=Array.from({length:n},()=>Array(n).fill(0)),q=Array.from({length:n},()=>Array(n).fill(0));
    for(const[a,v]of [[c.ordinary,1],[c.holes,-1]])for(const t of a){const vs=vertices(t);for(const i of vs){if(v>0)P[i]++;else H[i]++;for(const j of vs)if(i!==j){q[i][j]+=v;if(v<0)hp[i][j]++;}}}
    if(H.some((v,i)=>v>3||31+v-P[i]<0||31+v-P[i]>capQ(6-v)))return;
    for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(q[i][j]>capQ(6-H[i]-H[j]+hp[i][j]))return;
    sub.kept++;const z=canonicalDirectedH(c.rows,c.holes);if(!unique.has(z.key))unique.set(z.key,{rows:z.rows,holes:z.holes});
   },st);if(st.forkChoices!==pri.eligible||st.k4Free!==pri.legal)throw Error("first mismatch");
  });sum.parents++;sum.orientations+=rr.assignments;sum.nodes+=rr.nodes;sum.eligibleFirst+=sub.eligible;sum.legalFirst+=sub.legal;sum.keptFirst+=sub.kept;first.push([rr,sub]);
 }
 for(const c of unique.values()){
  const old=ordinaryFromRows(c.rows,c.holes),d=independentAttach(11,old,c.rows,31,0),st={forkChoices:0,k4Free:0,degreeCompatible:0};let reg=0;
  extend(last,old,c.rows,c.holes,130,0,null,v=>{if(v.rows.every((_,i)=>v.ordinary.filter(t=>t>>i&1).length-v.holes.filter(t=>t>>i&1).length===31)){reg++;pos.push(v);}},st);
  if(d.eligible!==st.forkChoices||d.legal!==st.k4Free)throw Error("last mismatch");
  sum.types++;sum.eligibleLast+=d.eligible;sum.legalLast+=d.legal;sum.signedRegular+=reg;lastRec.push([d.eligible,d.legal,reg]);
 }
 return {sum,first,roster:Array.from(unique.values()),lastRec,pos};
}
if(typeof module!=="undefined")module.exports={isolateSeven};
