import {pathToFileURL} from 'node:url';
import {models,canonicalCore,combos,permutations,fullMatrix,rhombusWitness,mixedRankWitness} from './nine-small-shapes.mjs';
function glueDefect(spec, lookups, apKey, limit=100000000) {
 const {t,edges}=spec,m=12-t,H=new Set(edges.map(([i,j])=>i*t+j));
 const independent=s=>edges.every(([i,j])=>!s.includes(i)||!s.includes(j));
 const blocks=[];
 for(let mask=1;mask<(1<<t);mask++){
   const I=Array.from({length:t},(_,i)=>i).filter(i=>mask&(1<<i));
   if(independent(I)&&Array.from({length:t},(_,i)=>i).filter(i=>!I.includes(i)).every(i=>!independent(I.concat(i))))blocks.push(I);
 }
 const pools=blocks.map(I=>new Map(lookups[m+'-'+(m+I.length)]));
 let cores=[...pools[0].keys()].filter(k=>pools.every(x=>x.has(k)));
 const out={shape:spec.name,coreSize:m,maximalIndependentSets:blocks,compatibleCores:cores.length,nodes:0,completions:0,rare:{},spectra:{},survivors:[],prunedBudget:0,prunedFibres:0};
 const varId=(a,b)=>t+a*t+b;
 const varsFor=I=>I.concat(I.flatMap((v,j)=>I.slice(0,j).map(u=>varId(u,v))));
 function weight(vs,order){let done=new Set();for(let j of order)for(let x of vs[j])done.add(x);return done}
 const vars=blocks.map(varsFor);
 for(const core of cores){
   const pool=pools.map(x=>x.get(core));let seq=[],seen=new Set();
   while(seq.length<blocks.length){
     const available=blocks.map((_,j)=>j).filter(j=>!seq.includes(j));
     available.sort((a,b)=>{
       const ca=vars[a].filter(v=>seen.has(v)).length,cb=vars[b].filter(v=>seen.has(v)).length;
       return cb-ca||pool[a].length-pool[b].length||a-b;
     });
     seq.push(available[0]);seen=weight(vars,seq);
   }
   const assignments=Array(t+t*t).fill(null), baseHist=[0,0,0,0,0,edges.length];
   for(const c of core)baseHist[+c]++;
   seen=new Set();
   const byPool=new Map();function retrieve(p,cols){let cache=byPool.get(p);
     if(!cache){cache={all:p.map(([P,E])=>P.concat(E)),indexes:new Map()};byPool.set(p,cache);}
     const sig=cols.join(',');if(!cache.indexes.has(sig)){const groups=new Map();for(const a of cache.all){const k=cols.map(z=>a[z]).join(':');if(!groups.has(k))groups.set(k,[]);groups.get(k).push(a);}cache.indexes.set(sig,groups);}return cache.indexes.get(sig);}
   const stages=seq.map((id,z)=>{const vv=vars[id],common=vv.map((v,j)=>seen.has(v)?j:-1).filter(j=>j>=0);
     const fresh=vv.map((v,j)=>!seen.has(v)?j:-1).filter(j=>j>=0);
     const p=pool[id],seeds=z===0&&spec.name==='four-matching'&&p.orbitSeeds?p.orbitSeeds:p;
     const groups=retrieve(seeds,common);for(const v of vv)seen.add(v);return {vv,common,fresh,groups,pool:p};
   });
   const future=stages.map((_,z)=>{const known=new Set(stages.slice(0,z+1).flatMap(s=>s.vv));const future=[];
     for(const st of stages.slice(z+2)){const subset=st.vv.map((v,i)=>known.has(v)?i:-1).filter(i=>i>=0);if(subset.length<2)continue;
       future.push([subset.map(i=>st.vv[i]),retrieve(st.pool,subset)]);}return future;});
   const sortedPairs=spec.name==='four-matching'?[[0,1],[2,3],[4,5],[6,7],[0,2],[2,4],[4,6]]:spec.name==='wedge-two-edges'?[[1,2],[3,4],[5,6],[3,5]]:[];
   const distinct=m>=6;
   const baseMat=Array.from({length:12},()=>Array(12).fill(-1));let pos=0;
   for(let j=1;j<m;j++)for(let i=0;i<j;i++)baseMat[i][j]=baseMat[j][i]=+core[pos++];
   for(const [i,j] of edges)baseMat[m+i][m+j]=baseMat[m+j][m+i]=5;
   function partialFeasible(){
     const hist=baseHist.slice(),k=edges.length;
     for(let i=0;i<t;i++){const p=assignments[i];if(p!==null)for(const c of p)hist[+c]++;}
     for(let j=1;j<t;j++)for(let i=0;i<j;i++){const c=assignments[varId(i,j)];if(c!==null)hist[c]++;}
     const unknown=66-hist.reduce((a,b)=>a+b,0);
     let possible=false;
     for(let low=0;low<5&&!possible;low++){
       if(hist[low]>14-k)continue;
       let need=Math.max(0,k-hist[low]),ok=true;
       for(let c=0;c<5;c++)if(c!==low){if(hist[c]>27-2*k){ok=false;break;}need+=Math.max(0,13-hist[c]);}
       possible=ok&&need<=unknown;
     }
     if(!possible){out.prunedBudget++;return false;}
     const M=baseMat.map(r=>r.slice());
     for(let i=0;i<t;i++){const p=assignments[i];if(p!==null)for(let j=0;j<m;j++)M[m+i][j]=M[j][m+i]=+p[j];}
     for(let j=1;j<t;j++)for(let i=0;i<j;i++){const c=assignments[varId(i,j)];if(c!==null)M[m+i][m+j]=M[m+j][m+i]=c;}
     const seenPairs=new Uint16Array(36);let tag=0;
     for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){
       tag+=4;
       for(let l=0;l<12;l++){const x=M[i][l],y=M[j][l];if(x<0||y<0)continue;
          const q=x*6+y; if(seenPairs[q]<tag)seenPairs[q]=tag;
          if(++seenPairs[q]>tag+2){out.prunedFibres++;return false;}}
     }
     return true;
   }
   function walk(depth){
     if(++out.nodes>limit)throw Error("Search bound at "+spec.name);
     if(!partialFeasible())return;
     if(depth===stages.length){
       const hist=baseHist.slice();
       for(let i=0;i<t;i++)for(const c of assignments[i])hist[+c]++;
       for(let j=1;j<t;j++)for(let i=0;i<j;i++)if(!H.has(i*t+j)){
         const col=assignments[varId(i,j)];if(col===null)throw Error("unbound edge");hist[col]++;
       }
       if(hist.reduce((x,y)=>x+y)!==66)throw Error("pair checksum");
       const s=hist.slice().sort((a,b)=>a-b);const rare=s.filter(z=>z>0&&z<=12).length;
       out.completions++;out.rare[rare]=(out.rare[rare]||0)+1;out.spectra[s.join(",")]=(out.spectra[s.join(",")]||0)+1;
       if(rare<3&&out.survivors.length<10000)out.survivors.push({core,assignments:assignments.map((x,i)=>[i,x]).filter(([i,x])=>x!==null),hist});
       return;
     }
     const {vv,common,fresh,groups}=stages[depth];
     const agree=common.map(j=>assignments[vv[j]]).join(":");
     for(const values of groups.get(agree)||[]){
       for(const j of fresh)assignments[vv[j]]=values[j];
       const live=assignments.slice(0,t).filter(x=>x!==null);
       if((!distinct||new Set(live).size===live.length)&&sortedPairs.every(([a,b])=>assignments[a]===null||assignments[b]===null||assignments[a]<=assignments[b])&&future[depth].every(([ids,vals])=>vals.has(ids.map(v=>assignments[v]).join(':'))))walk(depth+1);
       for(const j of fresh)assignments[vv[j]]=null;
     }
   }
   walk(0);
 }
 return out;
}

function indexBank(models,m){const index=new Map();for(const {mat} of models){const n=mat.length,all=Array.from({length:n},(_,i)=>i);for(const core of combos(n,m)){
const {key,frames}=canonicalCore(mat,core);if(!index.has(key))index.set(key,[]);index.get(key).push({mat,outside:all.filter(i=>!core.includes(i)),frames});
}}return index;}
function oneKey(idx,key){const out=new Map(), reps=new Set();for(const {mat,outside,frames} of idx.get(key)||[]){let best=null;
     if(!out.has(key))out.set(key,new Map());
     const bank=out.get(key);
     for(const [order,palette] of frames){
       const missing=[0,1,2,3,4].filter(v=>!palette.includes(v));
       permutations(missing,ext=>{
         const pal=palette.concat(ext);
         const prof=outside.map(v=>order.map(x=>pal.indexOf(mat[v][x])).join(""));
         permutations(outside.map((_,i)=>i),seq=>{
           const P=seq.map(i=>prof[i]);
           const E=[];for(let j=1;j<seq.length;j++)for(let i=0;i<j;i++)E.push(pal.indexOf(mat[outside[seq[i]]][outside[seq[j]]]));
           const key=P.join(",")+"|"+E.join("");
           if(best===null||key<best)best=key;bank.set(key,[P,E]);
         });
       });
     }

if(best!==null)reps.add(best);}return [...out].map(([k,r])=>{const pool=[...r.values()];pool.orbitSeeds=[...reps].map(s=>r.get(s));return [k,pool];});}
function getSizes(spec){let t=spec.t,m=12-t,sz=new Set();const ok=J=>spec.edges.every(([a,b])=>!J.includes(a)||!J.includes(b));for(let mask=1;mask<(1<<t);mask++){const I=Array.from({length:t},(_,i)=>i).filter(i=>mask&(1<<i));if(ok(I)&&Array.from({length:t},(_,i)=>i).filter(i=>!I.includes(i)).every(i=>!ok(I.concat(i))))sz.add(m+I.length);}return [...sz];}
function workKeys(spec,models,filter,cb){const m=12-spec.t,si=getSizes(spec);const index=si.map(n=>indexBank(models[n],m));const keys=[...index[0].keys()].filter(k=>index.every(v=>v.has(k))).sort();for(let j=0;j<keys.length;j++){if(!filter(j,keys.length))continue;const k=keys[j],look={};for(let i=0;i<si.length;i++)look[m+'-'+si[i]]=oneKey(index[i],k);const r=glueDefect(spec,look,null,1e9);cb(k,j,keys.length,r);}}function onePacked(idx,key){const out=new Map(), reps=new Set();for(const {mat,outside,frames} of idx.get(key)||[]){let best=null;
     if(!out.has(key))out.set(key,new Map());
     const bank=out.get(key);
     for(const [order,palette] of frames){
       const missing=[0,1,2,3,4].filter(v=>!palette.includes(v));
       permutations(missing,ext=>{
         const pal=palette.concat(ext);
         const prof=outside.map(v=>order.map(x=>pal.indexOf(mat[v][x])).join(""));
         permutations(outside.map((_,i)=>i),seq=>{
           const P=seq.map(i=>prof[i]);
           const E=[];for(let j=1;j<seq.length;j++)for(let i=0;i<j;i++)E.push(pal.indexOf(mat[outside[seq[i]]][outside[seq[j]]]));
           const key=P.join(",")+"|"+E.join("");
           if(best===null||key<best)best=key;if(!bank.has(key))bank.set(key,bank.size);
         });
       });
     }

if(best!==null)reps.add(best);}return [...out].map(([k,words])=>{const sample=words.keys().next().value, cols=sample.split('|')[0].split(',').length, width=cols+cols*(cols-1)/2;
 const data=new Uint16Array(width*words.size);for(const [word,id] of words){const [p,e]=word.split('|');const vals=p.split(',').map(w=>parseInt(w,5)).concat([...e].map(Number));data.set(vals,id*width);}
 return [k,{data,width,size:words.size,seeds:[...reps].map(w=>words.get(w)),indexes:new Map()}];});}
function packedMatching(bank,core){
 const t=8,m=4,k=4;const H=(a,b)=>Math.floor(a/2)===Math.floor(b/2);const B=[];for(let mask=0;mask<16;mask++){const I=[0,1,2,3].map(j=>2*j+((mask>>j)&1));B.push(I);}
 const eid=(i,j)=>8+i*8+j;const V=B.map(I=>I.concat(I.flatMap((y,j)=>I.slice(0,j).map(x=>eid(x,y)))));
 const order=[],bound=new Set();while(order.length<16){let b=-1,best=-1;for(let i=0;i<16;i++)if(!order.includes(i)){let q=V[i].filter(x=>bound.has(x)).length;if(q>best){best=q;b=i;}}order.push(b);for(const v of V[b])bound.add(v);}
 const assigned=new Int16Array(72).fill(-1),D=bank.data,T=bank.width,L=bank.size;const seen=new Set();
 function makeIndex(cols){const sig=cols.join(',');if(!bank.indexes.has(sig)){const a=Uint32Array.from({length:L},(_,i)=>i);a.sort((x,y)=>{for(const c of cols){let d=D[x*T+c]-D[y*T+c];if(d)return d;}return x-y;});bank.indexes.set(sig,a);}return bank.indexes.get(sig);}
 function probe(q){const {cols,ids,index}=q;function cmp(row){for(let i=0;i<cols.length;i++){let d=D[row*T+cols[i]]-assigned[ids[i]];if(d)return d;}return 0;}
   let lo=0,hi=L;while(lo<hi){const j=(lo+hi)>>>1;if(cmp(index[j])<0)lo=j+1;else hi=j;}if(lo===L||cmp(index[lo]))return [0,0];const start=lo;hi=L;while(lo<hi){const j=(lo+hi)>>>1;if(cmp(index[j])<=0)lo=j+1;else hi=j;}return [start,lo];}
 const stages=order.map(id=>{const vv=V[id],cc=[],fresh=[];for(let i=0;i<vv.length;i++)(seen.has(vv[i])?cc:fresh).push(i);for(const v of vv)seen.add(v);
 return {vv,cc,fresh,query:cc.length?{cols:cc,ids:cc.map(c=>vv[c]),index:makeIndex(cc)}:null};});
 const futures=stages.map((_,z)=>{const known=new Set(stages.slice(0,z+1).flatMap(s=>s.vv));const next=[];
 for(const st of stages.slice(z+2)){const cols=st.vv.map((id,j)=>known.has(id)?j:-1).filter(j=>j>=0);if(cols.length<2)continue;next.push({cols,ids:cols.map(j=>st.vv[j]),index:makeIndex(cols)});}return next;});
 const sortPairs=[[0,1],[2,3],[4,5],[6,7],[0,2],[2,4],[4,6]];
 const chars=Array.from({length:625},(_,i)=>i.toString(5).padStart(4,'0'));const ch=chars.map(w=>[...w].map(Number));
 const base=[0,0,0,0,0,4];for(const c of core)base[+c]++;const M=Array.from({length:12},()=>new Int8Array(12).fill(-1));let cur=0;for(let y=1;y<4;y++)for(let x=0;x<y;x++)M[x][y]=M[y][x]=+core[cur++];for(let i=0;i<t;i+=2)M[m+i][m+i+1]=M[m+i+1][m+i]=5;
 const out={nodes:0,completions:0,prunedBudget:0,prunedFibres:0,bankRows:L,seedRows:bank.seeds.length,survivors:[]};
 function check(){const hist=base.slice();for(let z=0;z<t;z++){let p=assigned[z];for(let i=0;i<4;i++){const col=p<0?-1:ch[p][i];M[i][m+z]=M[m+z][i]=col;if(col>=0)hist[col]++;}}for(let j=1;j<t;j++)for(let i=0;i<j;i++)if(!H(i,j)){const c=assigned[eid(i,j)];M[m+i][m+j]=M[m+j][m+i]=c;if(c>=0)hist[c]++;}
 const unknown=66-hist.reduce((a,b)=>a+b,0);let feasible=false;for(let low=0;low<5&&!feasible;low++){if(hist[low]>10)continue;let need=Math.max(0,4-hist[low]),ok=true;for(let c=0;c<5;c++)if(c!==low){if(hist[c]>19){ok=false;break;}need+=Math.max(0,13-hist[c]);}feasible=ok&&need<=unknown;}if(!feasible){out.prunedBudget++;return false;}
 const count=new Uint16Array(36);let tag=0;for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){tag+=4;for(let v=0;v<12;v++){const x=M[i][v],y=M[j][v];if(x<0||y<0)continue;const c=x*6+y;if(count[c]<tag)count[c]=tag;if(++count[c]>tag+2){out.prunedFibres++;return false;}}}return true;}
 function walk(z){out.nodes++;if(!check())return;if(z===16){out.completions++;out.survivors.push(M.map((row,i)=>Array.from(row).slice(i+1).join('')).join(''));return;}
 const st=stages[z];let ids,lo,hi;if(z===0){ids=bank.seeds;lo=0;hi=ids.length;}else{ids=st.query.index;[lo,hi]=probe(st.query);}
 for(let p=lo;p<hi;p++){const row=ids[p];for(const j of st.fresh)assigned[st.vv[j]]=D[row*T+j];if(sortPairs.every(([a,b])=>assigned[a]<0||assigned[b]<0||assigned[a]<=assigned[b])&&futures[z].every(q=>{const [a,b]=probe(q);return a<b;}))walk(z+1);for(const j of st.fresh)assigned[st.vv[j]]=-1;}}
 walk(0);return out;}
function decodeWord(word){const mat=Array.from({length:12},()=>Array(12).fill(-1));let t=0;for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)mat[i][j]=mat[j][i]=+word[t++];return mat;}
function toWord(mat){return mat.map((r,i)=>Array.from(r).slice(i+1).join('')).join('');}
function obstruction(word){const mat=decodeWord(word);const w=rhombusWitness(mat)||mixedRankWitness(mat);if(!w)throw Error('no planar obstruction for '+word);return {m:word,w};}
function runWide(){const wedge={"name":"wedge-two-edges","t":7,"edges":[[0,1],[0,2],[3,4],[5,6]]};const wide={wedge:{},matching:{}};workKeys(wedge,models,()=>true,(key,_j,_n,r)=>{if(r.completions!==r.survivors.length)throw Error('incomplete candidate output');wide.wedge[key]={nodes:r.nodes,completions:r.completions,witnesses:r.survivors.map(s=>obstruction(toWord(fullMatrix(wedge,s))))};});
const idx=indexBank(models[8],4);for(const key of [...idx.keys()].sort()){const bank=onePacked(idx,key)[0][1],r=packedMatching(bank,key);wide.matching[key]={nodes:r.nodes,completions:r.completions,bankRows:r.bankRows,seedRows:r.seedRows,witnesses:r.survivors.map(obstruction)};}return wide;}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)console.log(JSON.stringify(runWide(),null,2));
export {decodeWord,toWord,getSizes,glueDefect,indexBank,oneKey,workKeys};
