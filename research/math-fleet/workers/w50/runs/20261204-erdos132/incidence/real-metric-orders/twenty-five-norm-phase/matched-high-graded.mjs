import {build,search} from "./seventeen-digit-lifts.mjs";
import {cohort} from "./nineteen-digit-ten-lifts.mjs";

const size=Number(process.argv[2]), mode=process.argv[3],t=Number(process.argv[4]);
if (![4,5,6,7].includes(t)||![23,24,25].includes(size) || !["ring","tangent"].includes(mode))
  throw Error("specify 23, 24, or 25 and ring or tangent");
const V=Array.from({length:25},(_,i)=>i), mod=x=>(x%5+5)%5;
const pack=(x,y)=>mod(x)+5*mod(y);
const sub=(a,b)=>pack(a%5-b%5,(a/5|0)-(b/5|0));
const mul=(a,b)=>pack(a%5*(b%5)-2*(a/5|0)*(b/5|0),a%5*(b/5|0)+(a/5|0)*(b%5));
const conj=a=>pack(a%5,-(a/5|0)), inv=a=>V.find(b=>mul(a,b)===1);
const norm=a=>mod((a%5)**2+2*(a/5|0)**2);
const holes=V.slice(0,25-size), original=V.slice(25-size);
const candidates=new Map();
for(const a of original)for(const b of original)if(a!==b){
 const d=inv(sub(b,a)), H=holes.map(z=>mul(sub(z,a),d));
 const keys=[H,[...H].map(conj)].map(U=>U.sort((x,y)=>x-y).join(",")).sort();
 const k=keys[0];if(!candidates.has(k))candidates.set(k,[]);
 candidates.get(k).push([a,b]);
}
const used=new Set(), supports=[];
while(used.size<2*(t+1)){
 let best=null;
 for(const [key,pairs] of candidates){
  const taken=new Set(used),matching=[];
  for(const [a,b] of pairs)if(!taken.has(a)&&!taken.has(b)){
   matching.push([a,b]);taken.add(a);taken.add(b);
   if(taken.size===2*(t+1))break;
  }
  if(!best||matching.length>best.matching.length)best={key,matching};
 }
 if(!best.matching.length)throw Error("incomplete singleton anchor cover");
 supports.push(best);candidates.delete(best.key);
 for(const pair of best.matching)for(const a of pair)used.add(a);
}
const digit=z=>z%5+5*((z/25|0)%5);
const lane=z=>(z%25/5|0)+5*(z/125|0);
const lifts=V.map(d=>V.map(u=>d%5+5*(u%5)+25*((d/5|0)+5*(u/5|0))));
const threshold=size+t+1,required=size===25?11:9,budget=[0,3,3,3,3];
const table=build(mode), plans=cohort(budget,size,mode), nodes={nodes:0};
const out={size,t,mode,budget,anchorCover:supports,portfolios:plans.broad.palettes,
  feasiblePortfolios:plans.feasible.length,visits:0,deepCoarse:0,deepPossible:0,
  sameGradeCoarse:0,sameGradePossible:0,possible:0,samples:[]};

function paid(counts){
 let quota=0;
 for(let h=1;h<=4;h++){
  let sum=0;for(let c=h;c<25;c+=5){
   if(counts[c] && counts[c]<threshold)return false;
   sum+=Math.floor(counts[c]/threshold);
  }
  if(sum<2)return false;
  quota+=Math.min(3,sum);
 }
 return quota>=required;
}

for(const {key} of supports){
 const missing=new Set(key===""?[]:key.split(",").map(Number));
 const U=new Set(V.filter(x=>!missing.has(x)));
 for(const {palette} of plans.feasible){
  const ok=new Uint8Array(25);for(const c of palette)ok[c]=1;
  const near=lifts.map(L=>L.filter(w=>ok[table[0][w]]&&ok[table[1][w]]));
  search(table,mode,palette,mode==="ring"?"any":"nonaffine",nodes,size,null,U,P=>{
   out.visits++;
   const counts=new Uint16Array(25),deg=Array.from({length:size},()=>new Uint8Array(25));
   for(let i=0;i<size;i++)for(let j=0;j<i;j++){
    const c=table[P[i]][P[j]];counts[c]++;deg[i][c]++;deg[j][c]++;
   }
   const marks=[];
   function deep(i){
    if(marks.length===t)return paid(counts);
    for(let j=i;j<=size-(t-marks.length);j++){
     const delta=Uint8Array.from(deg[j]);for(const k of marks)delta[table[P[j]][P[k]]]++;
     for(const c of palette)counts[c]+=delta[c];
     marks.push(j);const yes=deep(j+1);marks.pop();
     for(const c of palette)counts[c]-=delta[c];
     if(yes)return true;
    }
    return false;
   }
   let coarse=true;
   for(const c of palette)if(counts[c] && counts[c]<threshold){
    const d=deg.slice(2).map(row=>row[c]).sort((a,b)=>b-a);
    const gain=d.slice(0,t).reduce((a,b)=>a+b,0),induced=Math.min(counts[c],Math.floor(gain/2),t*(t-1)/2);
    if(counts[c]+gain+induced<threshold){coarse=false;break;}
   }
   let deepYes=false;
   if(coarse){out.deepCoarse++;deepYes=deep(2);}
   if(deepYes)out.deepPossible++;
   const byNorm=[[],[],[],[],[]];
   for(let i=2;i<size;i++){
    const p=P[i],d=digit(p),options=[[],[],[],[],[]];
    for(const w of near[d])if(w!==p && P.every((v,j)=>i===j||ok[table[v][w]])){
     const h=norm(sub(lane(w),lane(p)));if(!h)throw Error("identical alternative");
     options[h].push(w);
    }
    for(let h=1;h<=4;h++)if(options[h].length)byNorm[h].push([i,options[h]]);
   }
   const pools=byNorm.filter(M=>M.length>=t);
   if(pools.length)out.sameGradeCoarse++;
   const chosen=[];
   function same(M,start){
    if(chosen.length===t)return paid(counts);
    for(let j=start;j<=M.length-(t-chosen.length);j++){
     const [i,L]=M[j];
     for(const w of L){
      if(!chosen.every(v=>ok[table[v][w]]))continue;
      const delta=new Uint8Array(25);
      for(let k=0;k<size;k++)if(k!==i)delta[table[P[k]][w]]++;
      for(const v of chosen)delta[table[v][w]]++;
      for(const c of palette)counts[c]+=delta[c];
      chosen.push(w);const yes=same(M,j+1);chosen.pop();
      for(const c of palette)counts[c]-=delta[c];
      if(yes)return true;
     }
    }
    return false;
   }
   const sameYes=pools.some(M=>same(M,0));
   if(sameYes)out.sameGradePossible++;
   if(sameYes||deepYes){out.possible++;if(out.samples.length<4)out.samples.push({key,palette,P,deepYes,sameYes});}
  });
 }
}
out.cliqueNodes=nodes.nodes;
console.log(JSON.stringify(out,null,2));
