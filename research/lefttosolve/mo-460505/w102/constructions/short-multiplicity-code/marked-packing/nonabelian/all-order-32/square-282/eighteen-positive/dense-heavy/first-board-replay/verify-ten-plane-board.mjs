// Independent projective-flat reconstruction. The board is literal input.
// No candidate lists, original continuation IDs, or prior proof trees are read.
import { readFileSync } from 'node:fs';
const maximum=[1323,1435,1253,1401,351];
const light=[1424,1284,1408,139,1,3,243,729,117,9,999,432,297];
const board=[[1323,1435,1408,139],[1323,1253,1424,1],[1323,1401,1284,3],[1323,351,243,729],[1435,1253,1284,117],[1435,1401,1424,9],[1435,351,1,734],[1253,1401,243,374],[1253,351,1408,448],[1401,351,117,1140]];
const marks=[...new Set([...maximum,...light,...board.flat()])];
const oldHeavy=marks.filter(x=>!maximum.includes(x)&&!light.includes(x));
const index=new Int16Array(2187).fill(-1);
const pg=[];
const trits=Array.from({length:2187},(_,x)=>Array.from({length:7},(_,j)=>Math.floor(x/3**j)%3));
const encode=d=>d.reduceRight((s,x)=>3*s+x,0);
const neg=trits.map(d=>encode(d.map(x=>(3-x)%3)));
const rep=x=>Math.min(x,neg[x]);
for(let x=1;x<2187;x++) if(rep(x)===x){index[x]=pg.length;pg.push(x);}
const plus=new Uint16Array(2187*2187);
for(let x=0;x<2187;x++)for(let y=0;y<2187;y++){
  if(x<3&&y<3)plus[x*2187+y]=(x+y)%3;
  else plus[x*2187+y]=3*plus[Math.floor(x/3)*2187+Math.floor(y/3)]+(x%3+y%3)%3;
}
const add=(x,y)=>plus[x*2187+y];
const sec=(x,y)=>[rep(add(x,y)),rep(add(x,neg[y]))];
function plane(a,b,c){
  const out=new Set();
  for(const x of [0,a,neg[a]])for(const y of [0,b,neg[b]])for(const z of [0,c,neg[c]])out.add(rep(add(add(x,y),z)));
  out.delete(0);return [...out].sort((a,b)=>a-b);
}
const objects=new Set(marks), fixedOrd=new Set(), doubleMask=light.map(()=>0);
for(const q of board){const pts=plane(...q);if(pts.length!==13)throw Error('bad board');
 for(const x of pts)if(!q.includes(x))fixedOrd.add(x);
 for(const h of q.filter(x=>maximum.includes(x)))for(const l of q.filter(x=>light.includes(x)))doubleMask[light.indexOf(l)]|=1<<maximum.indexOf(h);
}
const capIn=new Set(marks);
for(const [i,a] of marks.entries())for(const b of marks.slice(i+1))for(const y of sec(a,b))capIn.add(y);
const pc=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
// Count omissions per light and per maximum before filtering crossing secants.
function originMasks(){
 const choices=light.map((l,j)=>Array.from({length:32},(_,n)=>n).filter(k=>pc(k)===2-pc(doubleMask[j])/2 && !(k&doubleMask[j]) && maximum.every((h,i)=>((doubleMask[j]|k)>>i&1)||sec(h,l).every(x=>!fixedOrd.has(x)))));
 const patterns=[];
 function descend(j,counts,acc){
   if(j===light.length){if(counts.every(x=>x===2))patterns.push(acc.slice());return;}
   for(const k of choices[j]){const next=counts.map((x,i)=>x+((k>>i)&1));if(next.every(x=>x<=2))descend(j+1,next,[...acc,k]);}
 }
 descend(0,[0,0,0,0,0],[]);return patterns;
}
function assemble(mask, enumeratePivots=true){
 const forced=[];
 for(const [i,h] of maximum.entries()){
   for(const h2 of maximum.slice(i+1))forced.push([h,h2]);
   for(const [j,l] of light.entries())if(!(mask[j]>>i&1))forced.push([h,l]);
   for(const d of oldHeavy)forced.push([h,d]);
 }
 const blocked=new Set(fixedOrd);for(const [x,y] of forced)sec(x,y).forEach(v=>blocked.add(v));
 const pool=pg.filter(v=>!capIn.has(v)&&!blocked.has(v)&&maximum.every(h=>sec(v,h).every(x=>!blocked.has(x))));
 const pivots=enumeratePivots ? pg.filter(v=>!capIn.has(v)&&!blocked.has(v)&&marks.every(h=>sec(v,h).every(x=>!blocked.has(x)))) : [];
 return {mask,forced,blocked,pool,pivots};
}
function atPivot(g,z){
 const radial=new Set([z]);
 for(const v of marks)for(const x of sec(z,v))radial.add(x);
 const pool=g.pool.filter(y=>!radial.has(y)&&sec(y,z).every(s=>!g.blocked.has(s)&&!radial.has(s))&&maximum.every(h=>sec(h,y).every(x=>!radial.has(x))));
 return {z,pool,radial};
}
function coherent(g){const seen=new Map();for(const [a,b] of g.forced){const fixed=board.find(q=>q.includes(a)&&q.includes(b));const key=fixed?'D'+board.indexOf(fixed):'M'+a;for(const x of sec(a,b)){if(seen.has(x)&&seen.get(x)!==key)return false;seen.set(x,key);}}return true;}
const flatsByEdge=new Map();
// The quotient by the prescribed line has 121 projective directions.
// A fresh direction contributes all thirteen unprojected points of one plane.
function edgeFlats(a,b){
 const key=a+','+b;
 if(flatsByEdge.has(key))return flatsByEdge.get(key);
 const line=new Set([a,b,...sec(a,b)]),seen=new Set(line),list=[];
 for(const v of pg)if(!seen.has(v)){
   const pts=plane(a,b,v);
   if(pts.length!==13)throw Error('rank');
   pts.forEach(x=>seen.add(x));list.push(pts);
 }
 if(list.length!==121)throw Error('121 extensions expected');
 flatsByEdge.set(key,list);return list;
}
function clashesHeavy(x,y,z){
 // Two specified projective lines in the same plane intersect.
 const L=[x,y,...sec(x,y)];
 if(L.includes(z)||maximum.some(h=>L.includes(h)))return true;
 for(let i=0;i<5;i++){
   if(z&&sec(maximum[i],z).some(u=>L.includes(u)))return true;
   for(let j=0;j<i;j++)if(sec(maximum[i],maximum[j]).some(u=>L.includes(u)))return true;
 }
 return false;
}
// Force every known mark in a plane, then try only its remaining short slots.
function candidates(g,v){
 const {z,radial,pool}=v,news=new Set(pool);
 const forbidden=new Int16Array(2187);
 const fixedLines=g.forced.map(([a,b])=>({a,b,line:sec(a,b)}));
 for(const {line} of fixedLines)for(const x of line)forbidden[x]++;
 const edgeList=[];
 for(let m=0;m<5;m++)for(let j=0;j<light.length;j++)if(!((g.mask[j]|doubleMask[j])>>m&1))edgeList.push([maximum[m],light[j]]);
 const lookup=new Map(edgeList.map(([a,b],i)=>[a+','+b,i]));
 if(edgeList.length!==23)throw Error('lost open edges');
 const found=new Map();
 for(const [m,l] of edgeList) for(const P of edgeFlats(m,l)){
   const predetermined=P.filter(x=>objects.has(x));
   if(predetermined.length>4 || predetermined.some(x=>maximum.includes(x)&&x!==m))continue;
   if(predetermined.some(x=>light.includes(x)&&!lookup.has(m+','+x)))continue;
   if(P.some(x=>radial.has(x)||fixedOrd.has(x)))continue;
   const additions=P.filter(x=>news.has(x));
   const t=4-predetermined.length;
   const fill=(xs)=>{
     const q=[...predetermined,...xs].sort((a,b)=>a-b);
     const id=q.join(',');if(found.has(id))return;
     const O=P.filter(x=>!q.includes(x));let permitted=[];
     for(let i=1;i<q.length;i++)for(let j=0;j<i;j++) {
       const a=q[i],b=q[j],ss=sec(a,b);
       if(ss.some(x=>q.includes(x)))return;
       if(g.forcedHash.has(a*2187+b)||g.forcedHash.has(b*2187+a))permitted.push(...ss);
     }
     if(O.some(s=>forbidden[s]>permitted.filter(x=>x===s).length))return;
     const heavy=q.filter(x=>!maximum.includes(x)&&!light.includes(x));
     if(heavy.length===2&&clashesHeavy(heavy[0],heavy[1],z))return;
     for(const y of heavy)if((z&&sec(z,y).some(x=>O.includes(x)))||maximum.some(h=>h!==m&&sec(h,y).some(x=>O.includes(x))))return;
     const edges=q.filter(x=>light.includes(x)).map(x=>lookup.get(m+','+x));
     found.set(id,{q,P,O,heavy,m,edges,em:edges.reduce((a,e)=>a|1<<e,0),u:edges.length*(edges.length-1)/2,id});
   };
   if(t===0)fill([]);if(t===1)for(const a of additions)fill([a]);
   if(t===2)for(let i=0;i<additions.length;i++)for(let j=0;j<i;j++)fill([additions[i],additions[j]]);
 }
 return {values:[...found.values()],edgeList};
}
// Pair compatibility is cached. Child domains retain the candidates
// compatible with each selected host and disjointly covering its requirements.
function solve(g,v,c,subset=31,explicitEdges=null){
 const {z}=v, list=c.values;
 const limit=4, all=explicitEdges===null?c.edgeList.reduce((m,[x],j)=>m|((subset>>maximum.indexOf(x)&1)<<j),0):explicitEdges;
 const buckets=c.edgeList.map((_,i)=>list.filter(r=>r.em&(1<<i)));
 const order=buckets.map((b,i)=>[b.length,i]).sort((p,q)=>p[0]-q[0]||q[1]-p[1]).map(x=>x[1]);
 const fixedK=new Set([...marks,z]);
 const heavyCross=new Map();
 function heavyPair(x,y){
   if(x===y)return false;if(x>y)[x,y]=[y,x];
   const k=2187*x+y;if(heavyCross.has(k))return heavyCross.get(k);
   const bad=sec(x,y).some(s=>fixedK.has(s))||clashesHeavy(x,y,z);
   heavyCross.set(k,bad);return bad;
 }
 const baseH=new Set(oldHeavy);const selected=[];
 const steps=[0,0,0],dead={candidate:0,cap:0,defects:0};
 const tupleCache=new Map();
 function companions(x){if(!tupleCache.has(x))tupleCache.set(x,[...(z?sec(x,z):[]),...maximum.flatMap(h=>sec(x,h))]);return tupleCache.get(x);}
 const pairCache=new Map();
 function compatible(a,b){
  const key=a.i<b.i?a.i*list.length+b.i:b.i*list.length+a.i;
  const known=pairCache.get(key);if(known!==undefined)return known;
  let fit=!(a.em&b.em);
  if(fit){
    let common=0;
    for(const x of a.P)if(b.flags.has(x)){if(++common>1||!a.q.includes(x)||!b.q.includes(x)){fit=false;break;}}
  }
  if(fit)for(const [one,two] of [[a,b],[b,a]]){
    for(const y of one.heavy)if(!two.heavy.includes(y)&&companions(y).some(x=>two.ordinary.has(x))){fit=false;break;}
    if(!fit)break;
  }
  if(fit)for(const x of a.heavy)for(const y of b.heavy)if(heavyPair(x,y)){fit=false;break;}
  pairCache.set(key,fit);return fit;
 }
 list.forEach((row,i)=>{row.i=i;row.flags=new Set(row.P);row.ordinary=new Set(row.O);});
 const coveringRow=new Map(list.map(r=>[r.id,r]));
 const requiredLightLines=g.forced.filter(([a,b])=>light.includes(b)).map(([a,b])=>{
   const [s,t]=sec(a,b);return {a,b,s,t};
 });
 const demands=new Map();
 function requiredRowForPair(x,y){
   if(x>y)[x,y]=[y,x];
   const code=2187*x+y;
   if(demands.has(code))return demands.get(code);
   const [u,v]=sec(x,y);
   let demand=null;
   for(const line of requiredLightLines){
     if(u!==line.s&&u!==line.t&&v!==line.s&&v!==line.t)continue;
     if(demand!==null){demand=false;break;}
     const id=[x,y,line.a,line.b].sort((a,b)=>a-b).join(',');
     demand=coveringRow.get(id)||false;
     if(!demand)break;
   }
   demands.set(code,demand);
   return demand;
 }
 function futureLightConflict(x,y){
   if(!g.proveLightCrossings)return false;
   const demand=requiredRowForPair(x,y);
   if(demand===null)return false;
   if(demand===false)return true;
   return selected.some(s=>s!==demand&&!compatible(s,demand));
 }
 function go(mask,used,heavies,domain){
   steps[0]++;
   if(!mask)return selected.map(x=>x.q);
   const outstanding=order.filter(i=>(mask>>i)&1);
   const edge=outstanding.reduce((a,b)=>domain[a].length<=domain[b].length?a:b);
   for(const row of domain[edge]){
     if(used+row.u>limit)continue;
     steps[1]++;
     const h=new Set([...heavies,...row.heavy]);
     if(h.size>21)continue;
     const allHeavy=[...h];let omit=0,good=true;
     selected.push(row);
     for(let i=0;i<allHeavy.length&&good;i++)for(let j=0;j<i;j++) {
       const x=allHeavy[i],y=allHeavy[j];if(heavyPair(x,y)){dead.cap++;good=false;break;}
       const ss=sec(x,y);if(ss.some(s=>h.has(s))){dead.cap++;good=false;break;}
       if(selected.some(r=>r.heavy.includes(x)&&r.heavy.includes(y)))continue;
       if(ss.some(s=>v.radial.has(s)||fixedOrd.has(s)||selected.some(r=>r.ordinary.has(s)))||futureLightConflict(x,y))omit++;
       if(omit+used+row.u>limit){dead.defects++;good=false;break;}
     }
     if(good){
       const remaining=mask&~row.em,more=domain.slice();
       for(const i of outstanding)if((remaining>>i)&1){
         more[i]=domain[i].filter(r=>used+row.u+r.u<=limit&&!(r.em&row.em)&&compatible(r,row));
         if(!more[i].length){good=false;dead.candidate++;break;}
       }
       if(good){steps[2]++;const w=go(remaining,used+row.u,h,more);if(w)return w;}
     }
     selected.pop();
   }
   return null;
 }
 const solution=go(all,0,baseH,buckets);
 return {solution,nodes:steps[0],trials:steps[1],accepted:steps[2],dead};
}

const select=process.argv[2]||'all';
const pivotFree=select==='unpointed'||select==='unpointed-cores'||select==='unpointed-seven'||select==='unpointed-seven-alternatives';
const receipt=pivotFree
  ? JSON.parse(readFileSync(new URL('./pivot-free-board.json',import.meta.url)))
  : JSON.parse(readFileSync(new URL('./board-replay-cases.json',import.meta.url)));
const patterns=originMasks().map(mask=>assemble(mask,!pivotFree)).filter(coherent);
if(patterns.length!==40 || fixedOrd.size!==90 || marks.length!==22)throw Error('initial geometry');
for(const [i,g] of patterns.entries()){
 if(g.mask.join(',')!==receipt.omissions[i].join(','))throw Error('omission mismatch');
 g.forcedHash=new Set(g.forced.map(([a,b])=>a*2187+b));
}


if(select==='light-subsets') {
 const truth=JSON.parse(readFileSync(new URL('./first-pointed-subsets.json',import.meta.url)));
 const g=patterns[0],v=atPivot(g,964),c=candidates(g,v);
 for(const proof of truth.subsets){
   const edges=truth.open_edge_indices.reduce((bits,index,k)=>bits|(((proof.bits>>k)&1)<<index),0);
   const r=solve(g,v,c,16,edges);
   if(r.nodes!==proof.nodes||JSON.stringify(r.solution)!==JSON.stringify(proof.witness))
     throw Error('light subset '+proof.bits);
 }
} else if(select==='unpointed-seven-alternatives'){
 const seven=JSON.parse(readFileSync(new URL('./seven-spoke-cores.json',import.meta.url)));
 const unresolved=receipt.reduced_cases.filter(r=>r[1]!==16).map(r=>r[0]);
 if(unresolved.join(',')!==seven.extra_light_tests.map(r=>r[0]).join(','))throw Error('omission boundary');
 for(const [i,impossible] of seven.extra_light_tests){
  const g=patterns[i];g.proveLightCrossings=true;
  const v={z:0,radial:new Set(),pool:g.pool},c=candidates(g,v);
  const at351=c.edgeList.reduce((s,[m],j)=>s|((m===351?1:0)<<j),0),observed=[];
  for(const [j,[m,l]] of c.edgeList.entries()){
    if(m!==1401)continue;
    const r=solve(g,v,c,0,at351|(1<<j));
    if(!r.solution)observed.push(l);
  }
  if(observed.join(',')!==impossible.join(','))throw Error('other 1401 light decisions '+i);
 }
} else if(select==='unpointed-seven'){
 const seven=JSON.parse(readFileSync(new URL('./seven-spoke-cores.json',import.meta.url)));
 for(const [i,targetNodes,targetTrials] of seven.cases){
  const g=patterns[i];g.proveLightCrossings=true;
  const v={z:0,radial:new Set(),pool:g.pool},c=candidates(g,v);
  const wanted=c.edgeList.reduce((s,[m,l],j)=>s|
    ((m===351 || (m===1401 && l===1408) ? 1:0)<<j),0);
  if(pc(wanted)!==7)throw Error('incorrect seven-edge scope');
  const r=solve(g,v,c,0,wanted);
  if(r.solution||r.nodes!==targetNodes||r.trials!==targetTrials)throw Error('seven edges '+i);
 }
} else if(select==='unpointed'||select==='unpointed-cores'){
 const newRows=receipt;
 for(const [i,subset,solNodes,solTrials,poolSize,caseCount] of (select==='unpointed'?newRows.uniform_cases:newRows.reduced_cases)){
  const g=patterns[i];g.proveLightCrossings=true;
  const v={z:0,radial:new Set(),pool:g.pool},c=candidates(g,v);
  if(v.pool.length!==poolSize||c.values.length!==caseCount)throw Error('unpointed domain');
  const ans=solve(g,v,c,subset);
  if(ans.solution||ans.nodes!==solNodes||ans.trials!==solTrials)throw Error('unpointed witness '+i);
 }
} else {
 for(const row of receipt.cases){
  const [i,z,k,choices,nodes,trials,subset,coreNodes,coreTrials]=row;
  if(select==='sample'&&(z!==964||i!==0))continue;
  const g=patterns[i];
  if(!g.pivots.includes(z))throw Error('inadmissible pivot '+z);
  const v=atPivot(g,z),c=candidates(g,v);
  if(v.pool.length!==k||c.values.length!==choices)throw Error('domain mismatch '+i+' '+z);
  if(select!=='cores'){
   const ans=solve(g,v,c);
   if(ans.solution||ans.nodes!==nodes||ans.trials!==trials)throw Error('whole board '+i+' '+z);
  }
  if(subset){
   const ans=solve(g,v,c,subset);
   if(ans.solution||ans.nodes!==coreNodes||ans.trials!==coreTrials)throw Error('reduced obstruction '+i+' '+z);
  }
 }
 const actual=patterns.flatMap((g,i)=>g.pivots.map(z=>i+','+z));
 const supplied=receipt.cases.map(row=>row[0]+','+row[1]);
 if(actual.length!==663||new Set(actual).size!==663||JSON.stringify(actual)!==JSON.stringify(supplied))throw Error('boundary');
}
console.log('All requested integral projective checks passed: '+select);
