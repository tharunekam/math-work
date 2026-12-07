import fs from 'node:fs';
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
 const out={shape:spec.name,coreSize:m,maximalIndependentSets:blocks,compatibleCores:cores.length,nodes:0,completions:0,rare:{},spectra:{},survivors:[]};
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
   function walk(depth){
     if(++out.nodes>limit)throw Error("Search bound at "+spec.name);
     if(depth===stages.length){
       const hist=baseHist.slice();
       for(let i=0;i<t;i++)for(const c of assignments[i])hist[+c]++;
       for(let j=1;j<t;j++)for(let i=0;i<j;i++)if(!H.has(i*t+j)){
         const col=assignments[varId(i,j)];if(col===null)throw Error("unbound edge");hist[col]++;
       }
       if(hist.reduce((x,y)=>x+y)!==66)throw Error("pair checksum");
       const s=hist.slice().sort((a,b)=>a-b);const rare=s.filter(z=>z>0&&z<=12).length;
       out.completions++;out.rare[rare]=(out.rare[rare]||0)+1;out.spectra[s.join(",")]=(out.spectra[s.join(",")]||0)+1;
       if(rare<3&&out.survivors.length<64)out.survivors.push({core,assignments:assignments.map((x,i)=>[i,x]).filter(([i,x])=>x!==null),hist});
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

const files=process.argv.slice(2,4).map(p=>fs.readFileSync(p));
const digest=b=>createHash('sha256').update(b).digest('hex');
if(digest(files[0])!=='309b186be8fb24ac7ba66cc6f0e8db08192e23bf301377fb23dc53f79500ae61'||digest(files[1])!=='12fce913b52779c5ce843586ebb4b8e3d138ce76efd13f6a37f35b9c83fe666c')throw Error('Wrong input catalogues');
const models=unpackModels(...files.map(f=>JSON.parse(f)));
const specs=[{"name":"one","t":2,"edges":[[0,1]]},{"name":"two-star","t":3,"edges":[[0,1],[0,2]]},{"name":"two-matching","t":4,"edges":[[0,1],[2,3]]},{"name":"three-triangle","t":3,"edges":[[0,1],[0,2],[1,2]]},{"name":"three-star","t":4,"edges":[[0,1],[0,2],[0,3]]},{"name":"three-path","t":4,"edges":[[0,1],[1,2],[2,3]]},{"name":"three-wedge-and-edge","t":5,"edges":[[0,1],[0,2],[3,4]]},{"name":"three-matching","t":6,"edges":[[0,1],[2,3],[4,5]]}];
const lookup={};for(const [m,n] of [[10,11],[9,10],[9,11],[8,9],[8,10],[8,11],[7,9],[7,10],[6,9]])lookup[m+'-'+n]=projectBank(models[n],m);
const result={};for(const spec of specs){const {survivors,...info}=glueDefect(spec,lookup,null);if(survivors.length)throw Error('counterexample survived: '+spec.name);result[spec.name]={...info,failures:0};}
console.log(JSON.stringify(result,null,2));
