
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
function solve129(word,index){
  const n=11,ordinary=decodeWord(word,n),newHoles=ordinary.length===100?0:1;
  if(ordinary.length!==100&&ordinary.length!==98)throw Error("ordinary count");
  const oldHoles=5-newHoles,table=tables(n),stats={index,edges:ordinary.length,orientations:0,nodes:0,forkChoices:0,k4Free:0,degreeCompatible:0};
  const children=[];
  const walk=boundedRows(n,ordinary,oldHoles,rows=>{
    const holes=missingHoles(n,ordinary,rows);
    if(holes.length!==oldHoles)throw Error("wrong old holes");
    extend(table,ordinary,rows,holes,129,newHoles,null,child=>{
      const allHoles=missingHoles(12,child.ordinary,child.rows);
      if(allHoles.length!==5||child.ordinary.length!==129)throw Error("invalid 129/5 output");
      const degree=Array.from({length:12},(_,j)=>child.ordinary.filter(e=>e&(1<<j)).length);
      const hdegree=Array.from({length:12},(_,j)=>allHoles.filter(e=>e&(1<<j)).length);
      if(degree.some((v,j)=>v-2*hdegree[j]<29))throw Error("violates independent ten-point cap");
      children.push({rows:child.rows,holes:allHoles,degree,hdegree});
    },stats);
  });stats.nodes=walk.nodes;stats.orientations=walk.assignments;
  return {stats,children};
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

function verifyAll(inputs){
  const result={e129:{},e96:{}};
  for(const [key,edgeCount] of [["E100-H5.txt",100],["E98-H4.txt",98]]){
    const words=inputs[key].trim().split(/\s+/),records=[];
    for(const [index,word] of words.entries()){
      const primary=solve129(word,index).stats,ordinary=decodeWord(word,11);
      let total=0,legal=0;
      const walk=boundedRows(11,ordinary,edgeCount===100?5:4,rows=>{
        const r=independentAttach(11,ordinary,rows,129-edgeCount,edgeCount===100?0:1);
        total+=r.eligible;legal+=r.legal;
      });
      if(total!==primary.forkChoices||legal||primary.k4Free||walk.assignments!==primary.orientations)throw Error("E129 primary or independent mismatch");
      records.push([walk.assignments,total,legal]);
    }
    result.e129[key]=records;
  }
  const words=inputs["E72-H3.txt"].trim().split(/\s+/),parents=words.map(w=>decodeWord(w,10));
  const rows=inputs["E72-H3-rows.tsv"].trim().split(/\n/).map(l=>l.trim().split(/\s+/).map(Number));
  const table=tables(10),records=[];
  for(const row of rows){
    const [id,...r]=row,ordinary=parents[id],holes=missingHoles(10,ordinary,r);
    if(holes.length!==3||ordinary.length!==72)throw Error("invalid E72/H3 input");
    const primary={forkChoices:0,k4Free:0,degreeCompatible:0};
    extend(table,ordinary,r,holes,96,0,null,()=>{},primary);
    const second=independentAttach(10,ordinary,r,24,0);
    if(second.eligible!==primary.forkChoices||primary.k4Free||second.legal)throw Error("E96 primary or independent mismatch");
    records.push([second.eligible,second.legal]);
  }
  result.e96.records=records;return result;
}
if(typeof module!=="undefined"){module.exports={verifyAll};if(require.main===module){
  const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
  const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8"), inputs={};
  for(const name of ["E100-H5.txt","E98-H4.txt","E72-H3.txt","E72-H3-rows.tsv"])inputs[name]=read(name);
  const actual=verifyAll(inputs);
  assert.deepEqual(actual,JSON.parse(read("per-parent.json")));
  console.log(JSON.stringify({status:"verified",E129_eligible:3349710,E96_eligible:16015835,solutions:0}));
}}