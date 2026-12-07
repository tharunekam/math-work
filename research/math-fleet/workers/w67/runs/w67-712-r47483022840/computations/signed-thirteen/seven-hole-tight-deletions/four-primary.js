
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
function enumerateTightLeaf(parent,rootKind,addedHoles) {
 const {h,ordinary,orientation,holes,D}=parent,n=9,full=511,needed=rootKind==="centre"?64:66,target=needed+2*(h+addedHoles),table=tables(n);
 const {pairs,low,high}=table;
 const stats={forkChoices:0,k4Free:0,degreeCompatible:0},candidates=[];
 const allowedA=D.map(r=>[1,2,3].filter(a=>{const e=r-18+3*a;return e>=0&&e<=6&&(a!==3||e===6)}));
 function collect(child) {
   const reached=child.ordinary.filter(t=>t&512).map(t=>t^512),newholes=child.holes.filter(t=>t&512).map(t=>t^512);
   const mark=Array.from({length:9},(_,x)=>reached.filter(p=>p>>x&1).length-2*newholes.filter(p=>p>>x&1).length-4);
   const masks=allowedA.map((vals,x)=>vals.filter(a=>{const e=D[x]-18+3*a,d=a-mark[x];return d>=Math.max(0,e-3)&&d<=Math.min(3,e)&&(a!==3||d===3)}));
   if(masks.some(x=>!x.length))return;
   let sums=1;for(const opts of masks){let upd=0;for(const a of opts)upd|=sums<<a;sums=upd}if(!(sums&(1<<20)))return;
   candidates.push({mark,holes:newholes,incoming:child.rows.slice(0,9).reduce((m,r,i)=>m|((r>>9&1)<<i),0),outgoing:child.rows[9],local:reached});
 }
 if(addedHoles>1)throw Error("unsupported in this first stage");
 extend(table,ordinary,orientation,holes,target,addedHoles,null,collect,stats);
 return {stats,candidates};
}
function pairOptions(left,right,missingCount){
 const result=[],leftLinks=new Set(left.local),both=right.local.filter(p=>leftLinks.has(p));
 for(let dir=0;dir<3;dir++){
   const fork=(left.incoming&right.incoming)|(dir===1?left.outgoing:dir===2?right.outgoing:0);
   if(pop(fork)!==missingCount)continue;
   const ord=511^fork;
   if(both.some(p=>(p&ord)===p))continue;
   result.push({dir,ord});
 }
 return result;
}
function checkTriple(c,a,b,ca,cb,ab) {
 const rows=[0,0,0];
 for(const [i,j,t]of [[0,1,ca],[0,2,cb],[1,2,ab]])if(t.dir===1)rows[i]|=1<<j;else if(t.dir===2)rows[j]|=1<<i;
 return rows.every(m=>pop(m)<=1);
}
function testPartial(options){
 const ans=[];
 for(const [ci,c]of options.centres.entries())for(const [ai,a]of options.leaves.entries()){
 const cas=pairOptions(c,a,1);if(!cas.length)continue;
 for(let bi=ai;bi<options.leaves.length;bi++){
 const b=options.leaves[bi],cbs=pairOptions(c,b,1),abs=pairOptions(a,b,3);
 for(const ca of cas)for(const cb of cbs)for(const ab of abs)if(checkTriple(c,a,b,ca,cb,ab))ans.push({ci,ai,bi,ca,cb,ab});
 }
 }
 return ans;
}
function primary(e48,e50){
 const full=[];
 for(const [h,systems] of [[0,e48],[1,e50]]){
 const stats={h,parents:systems.length,parentNodes:0,orientations:0,selected:0,relaxedLeaves:0,relaxedCentre:0,relaxedSpecialCentre:0,simultaneousTriples:0};
 for(const ordinary of systems){
 const ar=boundedRows(9,ordinary,h,orientation=>{
 const holes=missingHoles(9,ordinary,orientation);if(holes.length!==h)throw Error("parent holes");
 const D=Array.from({length:9},(_,v)=>ordinary.filter(t=>t>>v&1).length-2*holes.filter(t=>t>>v&1).length);
 if(D.filter(t=>t===15).length<2)return;
 stats.selected++;const p={h,ordinary,orientation,holes,D};
 const leaves=enumerateTightLeaf(p,"leaf",1).candidates,centres=enumerateTightLeaf(p,"centre",0).candidates;
 stats.relaxedLeaves+=leaves.length;stats.relaxedCentre+=centres.length;
 if(!h){const plus=enumerateTightLeaf(p,"centre",1).candidates;stats.relaxedSpecialCentre+=plus.length;centres.push(...plus);}
 stats.simultaneousTriples+=testPartial({leaves,centres}).length;
 });stats.parentNodes+=ar.nodes;stats.orientations+=ar.assignments;
 }if(stats.simultaneousTriples)throw Error("unexcluded tight pattern");full.push(stats);
 }return full;
}
const read=require("node:fs").readFileSync;const path=require("node:path");
const get=f=>JSON.parse(read(path.join(__dirname,f),"utf8"));console.log(JSON.stringify(primary(get("E48-H0.json"),get("E50-H1.json")),null,2));
