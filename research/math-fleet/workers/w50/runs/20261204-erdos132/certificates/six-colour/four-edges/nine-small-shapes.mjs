import fs from 'node:fs';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
function canonicalCore(mat, objects) {
  let best=null, frames=[];
  const n=objects.length, perm=[], used=new Set();
  function step(prefix, palette) {
    if(perm.length===n){
      if(best===null||prefix<best){best=prefix;frames=[];}
      if(prefix===best)frames.push([perm.slice(),palette.slice()]);
      return;
    }
    for(const v of objects) if(!used.has(v)) {
      const next=palette.slice();let word=prefix;
      for(const u of perm){
        const c=mat[u][v];if(!next.includes(c))next.push(c);word+=String(next.indexOf(c));
      }
      if(best!==null && word>best.slice(0,word.length))continue;
      used.add(v);perm.push(v);step(word,next);perm.pop();used.delete(v);
    }
  }
  step("",[]);return {key:best,frames};
}
function combos(n,k) {
  let out=[];
  function pick(a,at){if(a.length===k){out.push(a.slice());return;}
    for(let i=at;i<=n-k+a.length;i++){a.push(i);pick(a,i+1);a.pop();}}
  pick([],0);return out;
}
function permutations(a, callback) {
  const v=a.slice();
  function rec(j){if(j===v.length){callback(v);return;}
    for(let i=j;i<v.length;i++){[v[i],v[j]]=[v[j],v[i]];rec(j+1);[v[i],v[j]]=[v[j],v[i]];}}
  rec(0);
}
function unpackModels(source,deck){
 const full={9:[],10:[],11:[]};
 for(const n of [9,10]){
   for(const [id,w] of source[n]){
     const mat=Array.from({length:n},()=>Array(n).fill(-1));let t=0;
     for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)mat[i][j]=mat[j][i]=w[t++];
     full[n].push({id,mat});
   }
 }
 const norm=new Map();
 for(const [tag,cards] of Object.entries(deck.cards[11]))for(const [S,W] of cards){
   const n=11,M=Array.from({length:n},()=>Array(n).fill(-1));let t=0;
   for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)M[i][j]=M[j][i]=+tag[t++];
   for(let k=0;k<S.length;k++)for(let i=0;i<4;i++)M[i][k+4]=M[k+4][i]=Math.floor(S[k]/5**(3-i))%5;
   t=0;for(let j=1;j<S.length;j++)for(let i=0;i<j;i++)M[i+4][j+4]=M[j+4][i+4]=+W[t++];
   const hash=canonicalCore(M,Array.from({length:11},(_,i)=>i)).key;
   if(!norm.has(hash))norm.set(hash,{id:norm.size,mat:M});
 }
 full[11]=[...norm.values()];return full;
}

function projectBank(models, coreSize) {
 const out=new Map();
 for(const {mat,id} of models) {
   const n=mat.length, all=Array.from({length:n},(_,i)=>i);
   for(const core of combos(n,coreSize)){
     const outside=all.filter(i=>!core.includes(i));
     const {key,frames}=canonicalCore(mat,core);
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
           bank.set(key,[P,E]);
         });
       });
     }
   }
 }
 return [...out].map(([key,rows])=>[key,[...rows.values()]]);
}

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
   const stages=seq.map(id=>{
     const vv=vars[id],common=vv.map((v,j)=>seen.has(v)?j:-1).filter(j=>j>=0);
     const fresh=vv.map((v,j)=>!seen.has(v)?j:-1).filter(j=>j>=0);
     const groups=new Map();
     for(const [P,E] of pool[id]){
       const values=P.concat(E);const k=common.map(j=>values[j]).join(":");
       if(!groups.has(k))groups.set(k,[]);groups.get(k).push(values);
     }
     for(const v of vv)seen.add(v);
     return {vv,common,fresh,groups};
   });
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
       if(!distinct||new Set(live).size===live.length)walk(depth+1);
       for(const j of fresh)assignments[vv[j]]=null;
     }
   }
   walk(0);
 }
 return out;
}

function runShape(spec, models){
 const t=spec.t,m=12-t;const sizes=new Set();
 for(let mask=1;mask<(1<<t);mask++){const I=Array.from({length:t},(_,i)=>i).filter(i=>mask&(1<<i));const ok=J=>spec.edges.every(([a,b])=>!J.includes(a)||!J.includes(b));if(ok(I)&&Array.from({length:t},(_,i)=>i).filter(i=>!I.includes(i)).every(i=>!ok(I.concat(i))))sizes.add(m+I.length);}
 const look={};for(const n of sizes)look[m+'-'+n]=projectBank(models[n],m);
 return glueDefect(spec,look,null,1000000000);
}function mixedRankWitness(M){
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
 for(let u=0;u<ss.length;u++)for(let w=u;w<ss.length;w++){const [a,b,c]=ss[u],[i,j,k]=ss[w];
   const p=Array(56).fill(0);for(const [x,y,v] of [[i,j,k],[j,k,i],[k,i,j]]){addProd(p,G[a][x],G[b][y],G[c][v],1);addProd(p,G[a][x],G[b][v],G[c][y],-1);}
   const factors=targets.get(norm(p));if(factors)return {anchor:0,rows:ss[u],columns:ss[w],nonzeroFactors:factors};
 }
 return null;
}
function fullMatrix(g,s){const m=12-g.t,t=g.t,M=Array.from({length:12},()=>Array(12).fill(-1));let i0=0;for(let j=1;j<m;j++)for(let i=0;i<j;i++)M[i][j]=M[j][i]=+s.core[i0++];const A=new Map(s.assignments);for(const [i,j]of g.edges)M[i+m][j+m]=M[j+m][i+m]=5;for(let j=0;j<t;j++){for(let i=0;i<m;i++)M[j+m][i]=M[i][j+m]=+A.get(j)[i];for(let i=0;i<j;i++)if(M[m+i][m+j]===-1)M[m+i][m+j]=M[m+j][m+i]=A.get(t+i*t+j);}
 return M;}function rhombusWitness(M){
 const rows=[],witnesses=[];function add(terms,x){const row=Array(6).fill(0);for(const [a,b] of terms)if(a>=0)row[a]+=b;if(row.every(z=>z===0))return;rows.push(row);witnesses.push(x);}
 for(let a=0;a<12;a++)for(let c=a+1;c<12;c++)for(let b=0;b<12;b++)if(b!==a&&b!==c)for(let d=b+1;d<12;d++)if(d!==a&&d!==c&&a<b&&c!==b){const side=M[a][b];if([M[b][c],M[c][d],M[d][a]].some(x=>x!==side))continue;
 add([[M[a][c],1],[M[b][d],1],[side,-4]],{diag:[a,c,b,d]});
 for(let y=0;y<12;y++) add([[M[a][y],2],[M[c][y],2],[M[b][y],-2],[M[d][y],-2],[M[a][c],-1],[M[b][d],1]],{balance:[a,c,b,d,y]});
 }
 function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a<0n?-a:a;}
 function reduce(rows){const B=[];for(let i=0;i<rows.length;i++){let v=rows[i].map(BigInt);for(let j=0;j<v.length;j++){if(v[j]===0n)continue;if(!B[j]){B[j]=v;break;}const u=B[j],l=v[j],p=u[j];v=v.map((a,k)=>a*p-u[k]*l);let g=0n;for(const a of v)g=gcd(g,a);if(g>1n)v=v.map(a=>a/g);}}return B.filter(Boolean).length;}
 const rank=reduce(rows);
 for(let i=0;i<6;i++)for(let j=-1;j<i;j++){const v=Array(6).fill(0);v[i]=1;if(j>=0)v[j]=-1;if(reduce(rows.concat([v]))===rank){const keep=rows.map((_,k)=>k);for(let k=keep.length-1;k>=0;k--){const sub=keep.filter((_,l)=>l!==k).map(t=>rows[t]);if(reduce(sub.concat([v]))===reduce(sub))keep.splice(k,1);}return {forcedZero:[i,j],witnesses:keep.map(q=>witnesses[q]),equations:keep.map(q=>rows[q])};}}
 return null;
}
const base=new URL('../../five-colour/hereditary/',import.meta.url);
const read=(name,expected,blob=false)=>{const bytes=fs.readFileSync(new URL(name,base));const d=createHash(blob?'sha1':'sha256');if(blob)d.update('blob '+bytes.length+'\0');if(d.update(bytes).digest('hex')!==expected)throw Error('input digest '+name);return JSON.parse(bytes);};
const hi=read('inputs.json','471d083cd33246d9aa7471861ae4e940f405c6f8',true);
const models=unpackModels(read('two-anchors/nine-and-ten-models.json','309b186be8fb24ac7ba66cc6f0e8db08192e23bf301377fb23dc53f79500ae61'),read('two-anchors/reconstruction/sorted-deck-10-through-13.json','12fce913b52779c5ce843586ebb4b8e3d138ce76efd13f6a37f35b9c83fe666c'));
for(const n of [6,7,8])models[n]=hi.models[n].map(([id,w])=>{const mat=Array.from({length:n},()=>Array(n).fill(-1));let j0=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)mat[i][j]=mat[j][i]=w[j0++];return {id,mat};});
const shapes=[{"name":"four-cycle","t":4,"edges":[[0,1],[1,2],[2,3],[0,3]]},{"name":"triangle-and-tail","t":4,"edges":[[0,1],[1,2],[0,2],[2,3]]},{"name":"triangle-plus-edge","t":5,"edges":[[0,1],[1,2],[0,2],[3,4]]},{"name":"four-star","t":5,"edges":[[0,1],[0,2],[0,3],[0,4]]},{"name":"five-path","t":5,"edges":[[0,1],[1,2],[2,3],[3,4]]},{"name":"four-tree-fork","t":5,"edges":[[0,1],[0,2],[0,3],[3,4]]},{"name":"path-plus-edge","t":6,"edges":[[0,1],[1,2],[2,3],[4,5]]},{"name":"star-plus-edge","t":6,"edges":[[0,1],[0,2],[0,3],[4,5]]},{"name":"two-wedges","t":6,"edges":[[0,1],[0,2],[3,4],[3,5]]},{"name":"wedge-two-edges","t":7,"edges":[[0,1],[0,2],[3,4],[5,6]]},{"name":"four-matching","t":8,"edges":[[0,1],[2,3],[4,5],[6,7]]}];
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
const wanted=process.argv.slice(2);const result={};for(const g of shapes.filter(g=>g.t<=6&&(!wanted.length||wanted.includes(g.name)))){const {survivors,...summary}=runShape(g,models);if(survivors.length!==summary.completions)throw Error('incomplete survivor bank');
 const geometricObstructions=survivors.map(s=>{const mat=fullMatrix(g,s);const w=(g.name==='four-cycle'?rhombusWitness(mat):mixedRankWitness(mat))||rhombusWitness(mat);if(!w)throw Error('unresolved '+g.name);
 return {matrix:mat.map((r,i)=>r.slice(i+1).join('')).join(''),witness:w};});result[g.name]={...summary,geometricObstructions,remaining:0};
}console.log(JSON.stringify(result,null,2));
}
export {models,canonicalCore,combos,permutations,projectBank,fullMatrix,mixedRankWitness,rhombusWitness};
