"use strict";
const fs=require("node:fs"),path=require("node:path");
const {loadExtendedModel}=require("./verify-extended-triple-caps.js");
const {buildProblem,fullOrientationScenarios,allowedLosses}=require("./replay-orientations.js");
const {minimumAllBudgets}=require("./replay-all-budgets.js");
const {globalProjection}=require("./replay-global-triple-projections.js");
const {exactSparseProjection}=require("./exact-three-spoke-masks.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
function addGlobalBounds(data,rows,capRows) {
 const certified=new Map(capRows.map(r=>[r.S.join(",")+"/"+r.mode,new Set(r.known)])),seen=new Set();
 for(const z of rows){
  const k=z.support.join(","),id=k+"/"+z.mode;
  if(!certified.get(id)?.has(z.prime)||seen.has(z.prime)||z.phases.length!==6)throw Error("uncertified or repeated global projection "+z.prime);
  const known=(data.known[k]??=[]);
  if(known.some(x=>String(x.prime)===z.prime))throw Error("existing projection "+z.prime);
  const b=[0,1].map(parity=>[0,1,2].map(i=>Math.max(...(parity?[1,2,4,5]:[0,3]).map(j=>z.phases[j].bounds[i]))));
  const phases=Array.from({length:6},(_,j)=>Array.from({length:7},(_,mask)=>[mask+1,...b[Number(j%3!==0)]]));
  known.push({prime:z.prime,mode:z.mode,phases});seen.add(z.prime);
 }
 return data;
}
function applyExactMaskRows(data,rows) {
 for(const r of rows){const key=r.support.join(","),z=data.known[key]?.find(x=>String(x.prime)===r.prime);
   if(!z||z.mode!==r.mode)throw Error("unknown projected prime");
   const grouped=[0,1].map(parity=>Array.from({length:7},(_,i)=>[i+1,...[1,2,3].map(k=>Math.max(...(parity?[1,2,4,5]:[0,3]).map(j=>r.phases[j][i][k]))) ]));
   z.phases=Array.from({length:6},(_,j)=>grouped[Number(j%3!==0)]);
 }
 return data;
}
function exactBudgetAt(c,k) {
 const {grid,points,pair,higher,supports}=c,full=63;
 const vertices=pair.map(s=>points[s].map(v=>v.map(BigInt)));
 const vals=points.map(v=>v?v.map(e=>e.map(BigInt)):null);
 const sizes=[0,1].map(h=>Array.from({length:6},(_,i)=>BigInt(grid[h][1<<i])));
 const bigGrid=sizes.map(side=>Array.from({length:64},(_,s)=>side.reduce((n,x,i)=>s&(1<<i)?n*x:n,1n)));
 for(let h=0;h<2;h++)for(let m=0;m<=63;m++)if(!Number.isSafeInteger(grid[h][m])||bigGrid[h][m]!==BigInt(grid[h][m]))throw Error("grid overflow");
 const edges=Array.from({length:64},(_,w)=>pair.flatMap((s,i)=>(s&w)===s&&(s&(w&-w))?[[s,i]]:[]));
 const variable=vertices.map((vs,i)=>vs.length===1?-1:i).filter(v=>v>=0).reverse(),slots=pair.map((_,i)=>variable.indexOf(i));
 const groups=higher.filter(s=>supports[s].length!==3||s<(full^s));
 const max=(x,y)=>x>y?x:y;
 const count=2**variable.length;
 let min=null;
 for(let idx=0;idx<count;idx++){
   const ab=vertices.map((v,i)=>v[slots[i]<0?0:1-((idx>>slots[i])&1)]);
   const Q=[Array(64).fill(0n),Array(64).fill(0n)];
   for(let h=0;h<2;h++){Q[h][0]=1n;
    for(let mask=1;mask<=full;mask++){const v=mask&-mask;let n=sizes[h][31-Math.clz32(v)]*Q[h][mask^v];
     for(const [s,i] of edges[mask])n-=ab[i][h]*Q[h][mask^s];Q[h][mask]=n;
    }
   }
   const dp=Array(k+1).fill(0n),weight=(a,w)=>a[0]*Q[0][w]+a[1]*Q[1][w];
   for(const s of groups){
     const t=full^s;let one=0n,two=null;
     for(const a of vals[s])one=max(one,weight(a,t));
     if(supports[s].length===3){
       for(const b of vals[t])one=max(one,weight(b,s));
       for(const a of vals[s])for(const b of vals[t]){const v=weight(a,t)+weight(b,s)-a[0]*b[0]-a[1]*b[1];two=two===null?v:max(two,v)}
     }
     for(let used=k;used>0;used--){const prior=dp[used];dp[used]=max(prior,dp[used-1]+one);
       if(used>=2&&two!==null)dp[used]=max(dp[used],dp[used-2]+two);
     }
   }
   const z=Q[0][full]+Q[1][full]-dp[k];if(min===null||z<min)min=z;
 }
 return {N:String(bigGrid[0][full]+bigGrid[1][full]),survive:String(min),endpoints:count};
}
function loadGlobalModel(read){
 const pack=loadExtendedModel(read),manifest=read("global-snapshot-48.json"),global=manifest.projection_files.flatMap(read),exact=read(manifest.exact_file);
 if(global.length!==manifest.global_primes||exact.length!==manifest.exact_primes)throw Error("snapshot size");
 for(const z of global){const got=globalProjection({S:z.support,mode:z.mode,prime:z.prime},z.moduli);if(JSON.stringify(got)!==JSON.stringify(z))throw Error("global bounds changed")}
 for(const z of exact){const got=exactSparseProjection({S:z.support,mode:z.mode,prime:z.prime});if(JSON.stringify(got)!==JSON.stringify(z))throw Error("exact masks changed")}
 addGlobalBounds(pack.data,global,read("extended-triple-caps.json"));applyExactMaskRows(pack.data,exact);
 return pack;
}
function verifyWide(data,orientation,row){
 const {p,U,F,loss,k}=row,sc=fullOrientationScenarios(U,p,orientation);
 if(sc.rows.length!==row.orientations||sc.rows.some(x=>!allowedLosses(x,sc,F).includes(loss.join(","))))throw Error("incomplete orientations");
 const build=j=>buildProblem(data,p,U,F,loss,j,true),first=build(p),shape=c=>JSON.stringify([Array.from(c.grid[0]),Array.from(c.grid[1]),c.points]);
 for(const j of (p?[2,4,5]:[3]))if(shape(build(j))!==shape(first))throw Error("different phase capacities");
 const exp=minimumAllBudgets(first),native=exactBudgetAt(first,k);
 if(exp.N!==row.N||exp.endpoints!==row.endpoints||exp.survivors[k]!==row.survive||native.N!==String(row.N)||native.survive!==String(row.survive)||native.endpoints!==row.endpoints||row.survive<=0)throw Error("independent exact budget mismatch");
 return native;
}
function verifyAdaptive(data,orientation,entry){
 const {p,U,k}=entry,sc=fullOrientationScenarios(U,p,orientation),covered=new Set();
 if(sc.rows.length!==entry.orientations)throw Error("wrong number of orientations");
 for(const w of entry.certificates){
  const phase=j=>buildProblem(data,p,U,w.F,w.loss,j,true),c=phase(p),signature=z=>JSON.stringify([Array.from(z.grid[0]),Array.from(z.grid[1]),z.points]);
  for(const j of (p?[2,4,5]:[3]))if(signature(phase(j))!==signature(c))throw Error("phase mismatch");
  const a=minimumAllBudgets(c),b=exactBudgetAt(c,k);
  if(w.survive<=0||a.survivors[k]!==w.survive||a.N!==w.N||a.endpoints!==w.endpoints||b.N!==String(w.N)||b.survive!==String(w.survive)||b.endpoints!==w.endpoints)throw Error("invalid orientation certificate");
  sc.rows.forEach((z,i)=>{if(allowedLosses(z,sc,w.F).includes(w.loss.join(",")))covered.add(i)});
 }
 if(covered.size!==sc.rows.length||covered.size!==entry.verified_coverage)throw Error("missing orientations");
 return covered.size;
}
module.exports={loadGlobalModel,verifyWide,verifyAdaptive,exactBudgetAt,addGlobalBounds};
if(require.main===module){const {data,orientation}=loadGlobalModel(read);const {verifyBudgetRow}=require("./replay-all-budgets.js");for(const row of read("global-snapshot-census.json"))verifyBudgetRow(data,orientation,row);console.log(JSON.stringify(verifyWide(data,orientation,read("global-snapshot-48.json").wide_row)));for(const row of read("global-adaptive-rows.json"))console.log(verifyAdaptive(data,orientation,row));}
