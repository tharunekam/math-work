"use strict";
/*
# Universal twelve-point bound for four holes

If E=128 and H=4 on twelve vertices, T=E−2H=120. Every eleven-point deletion has T≤90, and their sum is 9·120=12·90. Every tilted vertex degree is therefore 30. Four disjoint holes are treated by the complete perfect-matching packet. Otherwise the four holes cover fewer than twelve vertices. Deleting any uncovered vertex removes exactly 30 ordinary edges and leaves E98/H4 on eleven vertices.

The complete eleven-point E98/H4 ordinary roster contains 44 isomorphism types. The bound-124 packet derives that roster from maximum ten-point deletions; its source and input references are preserved in the W67 branch. All compatible directions, including singleton and empty rows, are considered. To restore the deleted vertex, choose disjoint incoming and outgoing sets. The new point lies on no hole, so every new nonfork triple is ordinary. There are 726,570 extensions with the required ordinary count among the 81 directed parents; every one contains an ordinary tetrahedron. Two independent link checks agree per parent. A separately ordered row assignment search reconstructs exactly the same 81 directed inputs, not merely the same total count.

Together with the disjoint case, no twelve-vertex template at H=4 has 128 ordinary triples, so E≤127. The proof uses the established global F12≤124 and sharp tilted T10≤66. Only this finite extremal statement is claimed. The complete combinatorial Lean proof remains pending.

*/
const fs=require("node:fs");
const path=require("node:path");
const assert=require("node:assert/strict");
const crypto=require("node:crypto");
const input=fs.readFileSync(path.join(__dirname,"../../signed-thirteen/seven-holes/tight-lower-vertices/E98-H4.txt"),"utf8");
const blob=crypto.createHash("sha1").update("blob "+Buffer.byteLength(input)+"\0").update(input).digest("hex");
assert.equal(blob,"5fed702f5d09baa834d97ba20fe44772ac7c9847");
const primary=(()=>{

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

function searchIsolated128(words) {
  const inputs=words.trim().split(/\s+/);
  const totals={parents:0,orientations:0,nodes:0,eligible:0,legal:0,regularTilted:0};
  const perParent=[],children=[];
  const table=tables(11);
  for(const [id,word] of inputs.entries()){
    const ordinary=decodeWord(word,11);if(ordinary.length!==98)throw Error("Expected 98 edges");
    const directions=[]; const stats={forkChoices:0,k4Free:0,degreeCompatible:0};let eligible=0,legal=0;
    const walk=boundedRows(11,ordinary,4,rows=>{
      directions.push(rows.slice()); const holes=missingHoles(11,ordinary,rows);if(holes.length!==4)throw Error("Expected four holes");
      extend(table,ordinary,rows,holes,128,0,null,child=>{
        const hd=Array.from({length:12},(_,u)=>holes.filter(h=>h&(1<<u)).length);
        const deg=hd.map((h,u)=>child.ordinary.filter(t=>t&(1<<u)).length);
        if(deg.every((p,u)=>p===30+2*hd[u])){
          totals.regularTilted++;children.push({id,rows:child.rows,holes,degree:deg});
        }
      },stats);
      const independent=independentAttach(11,ordinary,rows,30,0);
      eligible+=independent.eligible;legal+=independent.legal;
    });
    if(eligible!==stats.forkChoices||legal!==stats.k4Free)throw Error("Endpoint methods disagree at "+id);
    totals.parents++;totals.orientations+=walk.assignments;totals.nodes+=walk.nodes;
    totals.eligible+=eligible;totals.legal+=legal;
    perParent.push({id,nodes:walk.nodes,orientations:walk.assignments,directions,eligible,legal});
  }
  return {totals,perParent,children};
}
return searchIsolated128;
})();
const independent=(()=>{
function independentOrientations98(words) {
 const pop=x=>{let r=0;for(;x;x&=x-1)r++;return r;};
 const total={parents:0,directions:0,nodes:0,minDegree24Isolates:0};
 const records=[];
 for(const [index,word] of words.trim().split(/\s+/).entries()){
   const ordinary=new Set();let p=0;
   for(let i=0;i<11;i++)for(let j=i+1;j<11;j++)for(let k=j+1;k<11;k++)if(word[p++]==="1")ordinary.add((1<<i)|(1<<j)|(1<<k));
   if(p!==165||word.length!==p||ordinary.size!==98)throw Error("Malformed eleven-point parent");
   const domain=Array.from({length:11},(_,v)=>{
     const a=[];
     for(let m=0;m<2048;m++){if(m&(1<<v))continue;
       let valid=true;for(const t of ordinary)if((t&(1<<v))&&(m&(t^(1<<v)))===(t^(1<<v))){valid=false;break;}
       if(valid)a.push([m,pop(m)*(pop(m)-1)/2]);
     }
     return a.sort((x,y)=>y[1]-x[1]);
   });
   const order=Array.from({length:11},(_,i)=>i).sort((a,b)=>domain[a].length-domain[b].length||a-b);
   const row=Array(11).fill(0);let nodes=0;const directed=[];
   function visit(depth,forks){
     nodes++;if(forks>63)return;
     if(depth===11){if(forks!==63)return;
       const holes=[];for(let m=0;m<2048;m++)if(pop(m)===3){
         let sources=0;for(let i=0;i<11;i++)if((m&(1<<i))&&(row[i]&(m^(1<<i)))===(m^(1<<i)))sources++;
         if(sources>1||(sources&&ordinary.has(m)))throw Error("Inconsistent orientation");
         if(!sources&&!ordinary.has(m))holes.push(m);
       }
       if(holes.length!==4)throw Error("Wrong hole count");
       const isolated=Array.from({length:11},(_,i)=>i).filter(v=>holes.every(h=>!(h&(1<<v))));
       total.minDegree24Isolates+=isolated.filter(v=>[...ordinary].filter(t=>t&(1<<v)).length===24).length;
       directed.push(row.slice());return;
     }
     let upper=forks,choices=[];
     for(let k=depth;k<11;k++){const u=order[k];let forbidden=0;
       for(let l=0;l<depth;l++){const v=order[l];if(row[v]&(1<<u))forbidden|=1<<v;}
       const allowed=domain[u].filter(([m])=>!(m&forbidden));
       upper+=allowed[0][1];if(k===depth)choices=allowed;
     }
     if(upper<63)return;
     const u=order[depth];for(const [m,weight] of choices){row[u]=m;visit(depth+1,forks+weight);}
     row[u]=0;
   }
   visit(0,0);total.parents++;total.directions+=directed.length;total.nodes+=nodes;
   records.push({index,nodes,rows:directed});
 }
 return {total,records};
}
return independentOrientations98;
})();
const a=primary(input), b=independent(input);
const keys=rows=>rows.map(row=>row.join(",")).sort();
for(let i=0;i<a.perParent.length;i++)assert.deepEqual(keys(a.perParent[i].directions),keys(b.records[i].rows));
assert.deepEqual(a.totals,{parents:44,orientations:81,nodes:4464,eligible:726570,legal:0,regularTilted:0});
console.log(JSON.stringify({primary:a.totals,independent:b.total,exactParentOrientationSets:44},null,2));
