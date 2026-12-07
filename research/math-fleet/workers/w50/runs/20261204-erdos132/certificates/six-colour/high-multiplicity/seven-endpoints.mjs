import {models,canonicalCore,combos,permutations,fullMatrix} from '../four-edges/nine-small-shapes.mjs';
function smallShapes(k,tmax=6){const all=[];for(let t=4;t<=tmax;t++){const edge=[];for(let i=0;i<t;i++)for(let j=i+1;j<t;j++)edge.push([i,j]);const reps=new Map();
 const choose=(start,chosen)=>{if(chosen.length<k){for(let i=start;i<=edge.length-k+chosen.length;i++)choose(i+1,chosen.concat(i));return;}
 const M=Array.from({length:t},()=>Array(t).fill(0));for(const i of chosen){const [x,y]=edge[i];M[x][y]=M[y][x]=1;}const deg=M.map(z=>z.reduce((a,b)=>a+b));if(deg.includes(0))return;
 for(let i=0;i<t;i++)for(let j=i+1;j<t;j++){const common=[];for(let x=0;x<t;x++)if(M[i][x]&&M[j][x])common.push(x);if(common.length>2||M[i][j]&&common.length===2&&M[common[0]][common[1]])return;}
 const classes=[...new Set(deg)].sort((a,b)=>b-a).map(d=>[...Array(t).keys()].filter(i=>deg[i]===d));let best=null,order=[];function canon(j,p){if(j<classes.length){permutations(classes[j],q=>canon(j+1,p.concat(q)));return;}
 const word=edge.map(([a,b])=>M[p[a]][p[b]]).join('');if(best===null||word<best){best=word;order=p;}}canon(0,[]);
 if(!reps.has(best))reps.set(best,{name:k+'e-'+t+'v-'+best,t,edges:edge.filter((_,i)=>best[i]==='1')});};choose(0,[]);all.push(...reps.values());}return all;}function glueDefect(spec, lookups, apKey, limit=100000000) {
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
   const autos=spec.automorphisms??[];if(!spec.automorphisms&&spec.name!=='four-matching'&&spec.name!=='wedge-two-edges'&&t>=7){permutations(Array.from({length:t},(_,i)=>i),a=>{if(a.every((v,i)=>v===i)||!edges.every(([i,j])=>H.has(Math.min(a[i],a[j])*t+Math.max(a[i],a[j]))))return;autos.push([...a]);});spec.automorphisms=autos;}
   function canonicalPrefix(){for(const a of autos){for(let j=0;j<t;j++){if(a[j]===j)continue;const x=assignments[j],y=assignments[a[j]];if(x===null||y===null)break;if(x>y)return false;if(x<y)break;}}return true;}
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
       if((!distinct||new Set(live).size===live.length)&&canonicalPrefix()&&sortedPairs.every(([a,b])=>assignments[a]===null||assignments[b]===null||assignments[a]<=assignments[b])&&future[depth].every(([ids,vals])=>vals.has(ids.map(v=>assignments[v]).join(':'))))walk(depth+1);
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
function workKeys(spec,models,filter,cb){const m=12-spec.t,si=getSizes(spec);const index=si.map(n=>indexBank(models[n],m));const keys=[...index[0].keys()].filter(k=>index.every(v=>v.has(k))).sort();for(let j=0;j<keys.length;j++){if(!filter(j,keys.length))continue;const k=keys[j],look={};for(let i=0;i<si.length;i++)look[m+'-'+si[i]]=oneKey(index[i],k);const r=glueDefect(spec,look,null,1e9);cb(k,j,keys.length,r);}}function sharedCoreSearch(graphs,models,partition,cb){const m=12-graphs[0].t,sz=graphs.map(getSizes),ns=[...new Set(sz.flat())];const indexes=new Map(ns.map(n=>[n,indexBank(models[n],m)]));const cs=[...new Set([...indexes.values()].flatMap(ix=>[...ix.keys()]))].sort();
 for(let j=0;j<cs.length;j++){if(!partition(j,cs.length))continue;const key=cs[j], active=graphs.map((_,g)=>g).filter(g=>sz[g].every(n=>indexes.get(n).has(key)));const lu={};
 for(const n of new Set(active.flatMap(g=>sz[g])))lu[m+'-'+n]=oneKey(indexes.get(n),key);
 for(const g of active)cb(key,j,cs.length,graphs[g],glueDefect(graphs[g],lu,null,1e9));
 }}function mixedCertificate(M){
 const N=6, monomials=[],pos=new Map();
 for(let i=0;i<N;i++)for(let j=i;j<N;j++)for(let k=j;k<N;k++){pos.set([i,j,k].join(''),monomials.length);monomials.push([i,j,k]);}
 const z=()=>Array(N).fill(0), unit=i=>{const a=z();if(i>=0)a[i]=1;return a};
 const flats=[];for(let i=0;i<N;i++){flats.push({u:unit(i),tag:[i]});for(let j=0;j<i;j++){const a=unit(i);a[j]=-1;flats.push({u:a,tag:[i,j]});}}
 const loc=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>Array.from({length:N},(_,k)=>pos.get([i,j,k].sort().join('')))));
 function addProd(o,a,b,c,sgn){for(let i=0;i<N;i++)if(a[i])for(let j=0;j<N;j++)if(b[j])for(let k=0;k<N;k++)if(c[k])o[loc[i][j][k]]+=sgn*a[i]*b[j]*c[k];}
 function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return Math.abs(a);}
 function norm(v){let g=0;for(const x of v)if(x)g=gcd(g,x);if(!g)return '';if(v.find(x=>x)!==undefined&&v.find(x=>x)<0)g=-g;return v.map(x=>x/g).join(',');}
 const targets=new Map();for(let i=0;i<flats.length;i++)for(let j=i;j<flats.length;j++)for(let k=j;k<flats.length;k++){let a=Array(56).fill(0);addProd(a,flats[i].u,flats[j].u,flats[k].u,1);targets.set(norm(a),[flats[i].tag,flats[j].tag,flats[k].tag]);}
 const ss=[];for(let i=1;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)ss.push([i,j,k]);
 function element(i,j){let v=z();v[M[0][i]]++;v[M[0][j]]++;if(i!==j)v[M[i][j]]--;return v;}
 const G=Array.from({length:12},(_,i)=>Array.from({length:12},(_,j)=>i>0&&j>0?element(i,j):null));
 const orig=[],basis=[],meta=[];
 function gcdI(x,y){while(y){const t=x%y;x=y;y=t;}return x<0n?-x:x;}
 function elim(v,u,j){const a=v[j],b=u[j];for(let q=j;q<v.length;q++)v[q]=b*v[q]-a*u[q];let g=0n;for(let q=j+1;q<v.length;q++)if(v[q])g=gcdI(g,v[q]);if(g>1n)for(let q=j+1;q<v.length;q++)v[q]/=g;}
 function reduce(v,basis){v=v.map(BigInt);for(let j=0;j<56;j++){if(!v[j])continue;if(!basis[j])return {j,v};elim(v,basis[j],j);}return null;}
 const simple=[...targets].map(([p,factors])=>({p:p.split(',').map(Number),factors})).sort((a,b)=>a.p.filter(x=>x).length-b.p.filter(x=>x).length);
 function matched(){for(const t of simple)if(!reduce(t.p,basis))return t;return null;}
 function cert(t){let independent=orig.map((_,j)=>j);function spans(ids){const bs=[];for(const i of ids){let r=reduce(orig[i],bs);if(r)bs[r.j]=r.v;}return !reduce(t.p,bs);}
 for(let j=independent.length-1;j>=0;j--){const q=independent.filter((_,i)=>i!==j);if(spans(q))independent=q;}
 const n=independent.length,bs=[];for(let j=0;j<n;j++){const row=orig[independent[j]].concat(Array.from({length:n},(_,i)=>i===j?1:0));const rr=reduce(row,bs);if(!rr)throw Error('dependent');bs[rr.j]=rr.v;}
 let v=t.p.concat(Array(n).fill(0),[1]).map(BigInt);for(let j=0;j<56;j++)if(v[j]){const u=bs[j].concat([0n]);elim(v,u,j);}if(!v[56+n])throw Error('zero scale');const den=v.at(-1),coeff=v.slice(56,-1).map(x=>-x);for(let i=0;i<56;i++)if(den*BigInt(t.p[i])!==independent.reduce((z,ix,j)=>z+coeff[j]*BigInt(orig[ix][i]),0n))throw Error('identity mismatch');return {factors:t.factors,target:t.p,denominator:String(den),terms:independent.map((ix,j)=>({coefficient:String(coeff[j]),...meta[ix]}))};}
 for(let u=0;u<ss.length;u++)for(let w=u;w<ss.length;w++){const [a,b,c]=ss[u],[i,j,k]=ss[w];
   const p=Array(56).fill(0);for(const [x,y,v] of [[i,j,k],[j,k,i],[k,i,j]]){addProd(p,G[a][x],G[b][y],G[c][v],1);addProd(p,G[a][x],G[b][v],G[c][y],-1);}
   const r=reduce(p,basis);if(r){basis[r.j]=r.v;orig.push(p);meta.push({rows:ss[u],columns:ss[w]});if(orig.length%4===0||orig.length===56){const tar=matched();if(tar)return cert(tar);}}
 }
 const tar=matched();return tar?cert(tar):null;
}function fromKey(key){const mat=Array.from({length:12},()=>Array(12).fill(-1));let t=0;for(let j=1;j<12;j++)for(let i=0;i<j;i++)mat[i][j]=mat[j][i]=+key[t++];return mat;}
const k = Number(process.argv[2] || 5);
if (![5, 6, 7].includes(k)) throw Error('Choose k=5, 6 or 7');
const shard = Number(process.argv[3] || 0);
const shardCount = Number(process.argv[4] || 1);
if (!Number.isInteger(shard) || !Number.isInteger(shardCount) ||
    shard < 0 || shard >= shardCount) throw Error('Invalid core partition');

const graphs = smallShapes(k, 7).filter(g => g.t === 7);
const shapeCounts = {};
const classes = {};
const vertices = Array.from({length: 12}, (_, i) => i);
const scanned = [];
let totalKeys = 0;
function selectKey(index, count) {
  totalKeys = count;
  if (index % shardCount !== shard) return false;
  scanned.push(index);
  return true;
}
sharedCoreSearch(graphs, models, selectKey, (key, j, n, g, result) => {
  const a = shapeCounts[g.name] ||= {cores: 0, nodes: 0, completions: 0};
  a.cores++;
  a.nodes += result.nodes;
  a.completions += result.completions;
  if (result.completions !== result.survivors.length) throw Error('Truncated survivor list');
  for (const survivor of result.survivors) {
    const matrix = fullMatrix(g, survivor);
    const word = canonicalCore(matrix, vertices).key;
    if (classes[word]) continue;
    const canonical = fromKey(word);
    const certificate = mixedCertificate(canonical);
    if (!certificate) throw Error('Unresolved cubic ' + word);
    classes[word] = {
      representative: canonical.map((row, i) => row.slice(i + 1).join('')).join(''),
      certificate
    };
  }
});
const result = {shapeCounts, classes};
if (shardCount > 1) result.partition = {k, shard, shardCount, scanned, totalKeys, graphs: graphs.map(g => g.name)};
console.log(JSON.stringify(result, null, 2));
