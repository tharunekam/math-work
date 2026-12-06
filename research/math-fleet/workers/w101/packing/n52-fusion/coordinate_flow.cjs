"use strict";

// Each rectangle chooses one orientation and a start on each axis. On an
// interior grid line its starts and ends carry opposite transverse lengths.
// In a full square these edge flows cancel, and the length crossing each
// unit-wide strip is exactly the side. Remove each unsupported choice.
function domains(side, pieces, radius, freeLabels=[]) {
  const area=pieces.reduce((s,p)=>s+p.k*(p.k+1),0);
  if(area!==side*side||new Set(pieces.map(p=>p.k)).size!==pieces.length)
    throw Error("Expected distinct oblong labels with the area of the board");
  if(!Number.isInteger(radius)||radius<0)throw Error("Invalid radius");
  const free=new Set(freeLabels);
  if(free.size!==freeLabels.length||freeLabels.some(k=>!pieces.some(p=>p.k===k)))throw Error("Invalid unrestricted label");
  return [0,1].map(axis=>pieces.map(p=>{
    const reach=free.has(p.k)?side:radius;
    const values=[],center=axis===0?p.x:p.y;
    for(let rot=0;rot<=1;rot++) {
      const len=p.k+(axis===0?rot:1-rot),weight=2*p.k+1-len;
      for(let pos=Math.max(0,center-reach);pos<=Math.min(side-len,center+reach);pos++)
        values.push({pos,rot,len,weight});
    }
    return values;
  }));
}

function flow(values, cut, strip) {
  if(strip)return values.pos<=cut&&cut<values.pos+values.len?values.weight:0;
  if(values.pos===cut)return values.weight;
  if(values.pos+values.len===cut)return -values.weight;
  return 0;
}

// A bit z in a sum table denotes attainable offset z from its minimum.
// Prefixes stay offsets from the sum of group minima, so no negative
// shifts or truncation of signed possibilities are required.
function supports(groups,target) {
  let minimum=0;
  const opts=groups.map(g=>{
    const m=Math.min(...g);minimum+=m;
    return g.map(v=>v-m);
  });
  const wanted=target-minimum;
  if(wanted<0)return null;
  const extend=(bits,values)=>{
    let out=0n;
    for(const v of values)out|=bits<<BigInt(v);
    return out;
  };
  const prefix=[1n];
  for(const group of opts)prefix.push(extend(prefix.at(-1),group));
  if(!((prefix.at(-1)>>BigInt(wanted))&1n))return null;
  // Bit i in need says a prefix sum of i can still lead to the target.
  let need=1n<<BigInt(wanted);
  const answer=new Array(opts.length);
  for(let i=opts.length-1;i>=0;i--) {
    let prev=0n;const allowed=new Set();
    for(let j=0;j<opts[i].length;j++) {
      const before=need>>BigInt(opts[i][j]);
      if((prefix[i]&before)!==0n){allowed.add(groups[i][j]);prev|=before;}
    }
    answer[i]=allowed;need=prev;
  }
  return answer;
}

function propagate(side, input, stats) {
  let d=input.map(axis=>axis.map(group=>group.slice()));
  for(;;) {
    const before=d.flat().reduce((s,g)=>s+g.length,0);
    if(d.some(axis=>axis.some(g=>g.length===0)))return null;
    for(const axis of [0,1]){
      const current=d[axis];
      for(const strip of [false,true])for(let cut=0;cut<=(strip?side-1:side);cut++) {
        let target=strip?side:cut===0?side:cut===side?-side:0;
        const groups=[],which=[];
        for(let i=0;i<current.length;i++){
          const vals=Array.from(new Set(current[i].map(v=>flow(v,cut,strip))));
          if(vals.length===1)target-=vals[0];
          else {groups.push(vals);which.push(i);}
        }
        const yes=supports(groups,target);
        if(!yes){stats[strip?"strip_conflicts":"edge_conflicts"]++;stats.last_conflict={axis,strip,cut,target,groups,which};return null;}
        for(let j=0;j<groups.length;j++)if(yes[j].size!==groups[j].length){
          const i=which[j],old=current[i];
          current[i]=old.filter(v=>yes[j].has(flow(v,cut,strip)));
          stats[strip?"strip_values":"edge_values"]+=old.length-current[i].length;
        }
      }
    }
    for(const axis of [0,1]) {
      // With orientations fixed, positions on the opposite axis are free
      // inside the current domain. Extremes suffice to witness a separation.
      const bounds=d[1-axis].map(group=>[0,1].map(r=>{
        const a=group.filter(v=>v.rot===r);
        if(!a.length)return null;
        return {end:Math.min(...a.map(v=>v.pos+v.len)),start:Math.max(...a.map(v=>v.pos))};
      }));
      const ranges=d[axis].map(group=>[0,1].map(r=>{
        const a=group.filter(v=>v.rot===r);
        if(!a.length)return null;
        return {end:Math.min(...a.map(v=>v.pos+v.len)),start:Math.max(...a.map(v=>v.pos))};
      }));
      for(let i=0;i<d[axis].length;i++){
        const old=d[axis][i];
        d[axis][i]=old.filter(v=>{
          const own=bounds[i][v.rot];
          if(!own)return false;
          for(let j=0;j<bounds.length;j++)if(i!==j){
            let can=false;
            for(let r=0;r<2;r++){
              const p=bounds[j][r],q=ranges[j][r];
              if(p&&q&&(own.end<=p.start||p.end<=own.start||v.pos+v.len<=q.start||q.end<=v.pos)){
                can=true;break;
              }
            }
            if(!can)return false;
          }
          return true;
        });
        stats.pair_values+=old.length-d[axis][i].length;
        if(!d[axis][i].length){stats.pair_conflicts++;return null;}
      }
    }
    if(before===d.flat().reduce((s,g)=>s+g.length,0))return d;
  }
}

function search(side,pieces,radius,budget=10000,freeLabels=[]) {
  const stats={nodes:0,edge_conflicts:0,strip_conflicts:0,pair_conflicts:0,
    edge_values:0,strip_values:0,pair_values:0};
  function visit(input) {
    if(stats.nodes===budget)return {status:"budget"};
    stats.nodes++;
    const d=propagate(side,input,stats);
    if(!d)return {status:"excluded"};
    let smallest=Infinity,ax=-1,id=-1;
    for(let a=0;a<2;a++)for(let i=0;i<pieces.length;i++){
      const k=d[a][i].length;
      if(k>1&&k<smallest){smallest=k;ax=a;id=i;}
    }
    if(ax===-1){
      const tiles=pieces.map((p,i)=>({k:p.k,x:d[0][i][0].pos,y:d[1][i][0].pos,
        width:d[0][i][0].len,height:d[1][i][0].len}));
      const g=new Uint8Array(side*side);
      for(const p of tiles){
        if(p.width+p.height!==2*p.k+1||p.width*p.height!==p.k*(p.k+1))throw Error("Invalid orientation");
        for(let y=p.y;y<p.y+p.height;y++)for(let x=p.x;x<p.x+p.width;x++)
          if(g[y*side+x]++)throw Error("Overlapping witness");
      }
      if(g.some(n=>n!==1))throw Error("Uncovered witness");
      return {status:"witness",tiles};
    }
    const center=ax===0?pieces[id].x:pieces[id].y,rot=pieces[id].width-pieces[id].k;
    const options=d[ax][id].slice().sort((a,b)=>Math.abs(a.pos-center)-Math.abs(b.pos-center)||
      Math.abs(a.rot-rot)-Math.abs(b.rot-rot));
    for(const choice of options){
      const child=d.slice();child[ax]=d[ax].slice();child[ax][id]=[choice];
      const result=visit(child);
      if(result.status!=="excluded")return result;
    }
    return {status:"excluded"};
  }
  return {...visit(domains(side,pieces,radius,freeLabels)),radius,freeLabels,stats};
}
module.exports={domains,flow,supports,propagate,search};
if(require.main===module){
  const {readFileSync}=require("node:fs");
  const {readTable}=require("./overlap_repair.cjs");
  const [file,side,radius,budget,...free]=process.argv.slice(2);
  console.log(JSON.stringify(search(Number(side),readTable(readFileSync(file,"utf8")),Number(radius),
    budget===undefined?10000:Number(budget),free.map(Number))));
}
