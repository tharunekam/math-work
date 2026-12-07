import {readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
function graph(n,word){const G=Array.from({length:n},()=>Array(n).fill(-1));let z=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)G[i][j]=G[j][i]=word[z++];return G}
function permutations(x){if(!x.length)return [[]];return x.flatMap((v,i)=>permutations(x.filter((_,j)=>i!==j)).map(s=>[v,...s]))}
function subsets(n,r){const out=[];for(let m=1;m<1<<n;m++){const s=[];for(let i=0;i<n;i++)if(m>>i&1)s.push(i);if(s.length===r)out.push(s)}return out}
function flav(G,t){const names=new Map();let s=0;for(let i=0;i<t.length;i++)for(let j=i+1;j<t.length;j++){const x=G[t[i]][t[j]];if(!names.has(x))names.set(x,names.size);s=s*5+names.get(x)}return [s,names]}
function baseBank(roots){
 const atlas=new Map(),five=permutations([0,1,2,3,4]);for(let r=0;r<roots.length;r++){
  const w=roots[r],q=Math.max(...w)+1;if(q>5)continue;const G=graph(7,w);
  for(const b of subsets(7,5)){
   const rest=[0,1,2,3,4,5,6].filter(i=>!b.includes(i)),s=five.map(p=>p.map(i=>b[i])),norm=s.map(t=>flav(G,t)),key=Math.min(...norm.map(x=>x[0]));
   let bank=atlas.get(key);if(!bank)atlas.set(key,bank=new Map());
   for(let z=0;z<s.length;z++){const [k,labels]=norm[z];if(k!==key)continue;
    const unlab=Array.from({length:q},(_,x)=>x).filter(x=>!labels.has(x)),avail=Array.from({length:5-labels.size},(_,x)=>x+labels.size);
    const seen=new Set();for(let colors of permutations(avail)){colors=colors.slice(0,unlab.length);const cs=colors.join('');if(seen.has(cs))continue;seen.add(cs);
     const c=new Map(labels);unlab.forEach((v,i)=>c.set(v,colors[i]));
     const [a,d]=rest.map(v=>s[z].reduce((acc,i)=>5*acc+c.get(G[v][i]),0));
     const lo=Math.min(a,d),hi=Math.max(a,d),pair=lo*3125+hi,edge=c.get(G[rest[0]][rest[1]]);
     const prior=bank.get(pair)||0;bank.set(pair,prior|(1<<edge));
    }
   }
  }
 }
 return [...atlas].map(([key,b])=>[key,[...b]]);
}
function graphBank(rows){const adj=new Map();function put(a,b,c){if(!adj.has(a))adj.set(a,new Map());adj.get(a).set(b,c)}for(const [v,c] of rows){let a=Math.floor(v/3125),b=v%3125;put(a,b,c);put(b,a,c)}return adj}
function sweep(bank,feed){let metrics={anchors:bank.length,unweighted:0n,weighted:0n,distinct:0n};for(const [k,rows] of bank){const a=graphBank(rows),v=[...a.keys()].sort((x,y)=>x-y);for(let i=0;i<v.length;i++)for(let j=i;j<v.length;j++){const x=v[i],z=v[j],p=a.get(x),q=a.get(z),common=[...p.keys()].filter(t=>q.has(t)).sort((x,y)=>x-y);for(let f=0;f<common.length;f++)for(let g=f;g<common.length;g++){const y=common[f],t=common[g];if(y<x||(y===x&&t<z))continue;const vs=[x,z,y,t];if(vs.some(h=>vs.filter(y=>y===h).length>2))continue;const e=[p.get(y),p.get(t),q.get(y),q.get(t)],weight=e.reduce((s,m)=>s*m.toString(2).replace(/0/g,'').length,1);metrics.unweighted++;metrics.weighted+=BigInt(weight);if(new Set(vs).size===4)metrics.distinct+=BigInt(weight);if(feed)feed(k,vs,e)}}}return Object.fromEntries(Object.entries(metrics).map(([k,v])=>[k,String(v)]))}
function allFiveWords(words){const ar=permutations([0,1,2,3,4]),edges=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)edges.push([i,j]);const perms=ar.map(arr=>edges.map(([i,j])=>{let a=arr[i],b=arr[j];if(a>b)[a,b]=[b,a];return edges.findIndex(e=>e[0]===a&&e[1]===b)}));const m=new Map();for(let r=0;r<words.length;r++)for(const p of perms){let next=0,names=[-1,-1,-1,-1,-1,-1],code=0;for(const ti of p){const c=words[r][ti];if(names[c]===-1)names[c]=next++;code=6*code+names[c]}if(m.has(code)&&m.get(code)!==r)throw Error('equiv roots');m.set(code,r)}return m}
function decode(k,l,base){const a=[];while(l--){a.unshift(k%base);k=Math.floor(k/base)}return a}
function matrix(k,v,e){const G=Array.from({length:9},()=>Array(9).fill(-1));function set(i,j,x){G[i][j]=G[j][i]=x}const b=decode(k,10,5);let z=0;for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)set(i,j,b[z++]);for(let a=0;a<4;a++)decode(v[a],5,5).forEach((c,i)=>set(i,5+a,c));set(5,6,5);set(7,8,5);for(let a=0;a<2;a++)for(let h=0;h<2;h++)set(5+a,7+h,e[2*a+h]);return G}
function categories(p,vals,fn){if(!p.length){fn(vals);return}for(let c=0;c<5;c++)if(p[0]>>c&1)categories(p.slice(1),[...vals,c],fn)}
function fiveObstruction(G,choices,bank){const buf=new Int8Array(6);for(const s of choices){buf.fill(-1);let code=0,next=0;for(let a=0;a<5;a++)for(let b=a+1;b<5;b++){const c=G[s[a]][s[b]];if(buf[c]===-1)buf[c]=next++;code=code*6+buf[c]}if(!bank.has(code))return code}return -1}
function subword(G,s){const names=new Int8Array(6);names.fill(-1);let k=0,next=0;for(let a=0;a<s.length;a++)for(let b=a+1;b<s.length;b++){const c=G[s[a]][s[b]];if(names[c]===-1)names[c]=next++;k=k*6+names[c]}return k}
function edgeperms(n){const q=Array.from({length:n},(_,i)=>i),P=[],e=Array.from({length:n},()=>Array(n).fill(-1));for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){e[i][j]=e[j][i]=P.length;P.push([i,j])}return permutations(q).map(t=>P.map(([i,j])=>e[t[i]][t[j]]))}
function permword(w,p,names){names.fill(-1);let k=0,next=0;for(let f=0;f<p.length;f++){const c=w[p[f]];if(names[c]===-1)names[c]=next++;k=k*6+names[c]}return k}
function restrictionList(G,n){return subsets(9,n).filter(s=>(s.includes(5)&&s.includes(6))||(s.includes(7)&&s.includes(8))).map(s=>subword(G,s))}
function classifyQuery(rows,n,query){const perms=edgeperms(n),hits=new Map(),names=new Int8Array(6);for(let r=0;r<rows.length;r++){const w=rows[r];for(const p of perms){const code=permword(w,p,names);if(query.has(code))hits.set(code,r)}}return hits}
function canonWord(code,n,perms,names){const w=decode(code,n*(n-1)/2,6);let best=Infinity;for(const p of perms){const k=permword(w,p,names);if(k<best)best=k}return best}
function singleBank(roots){
 const n=7,order=permutations([0,1,2,3,4,5,6]),ep=edgeperms(n),buf=new Int8Array(6),groups=new Map();
 for(let r=0;r<roots.length;r++){
  const w=roots[r],q=Math.max(...w)+1;if(q>5)continue;const G=graph(8,w);
  for(let ex=0;ex<8;ex++){
   const S=[0,1,2,3,4,5,6,7].filter(i=>i!==ex),word=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)word.push(G[S[i]][S[j]]);
   let best=Infinity,found=[];for(let pi=0;pi<ep.length;pi++){buf.fill(-1);let k=0,next=0;for(const h of ep[pi]){const c=word[h];if(buf[c]===-1)buf[c]=next++;k=k*5+buf[c]}if(k<best){best=k;found=[pi]}else if(k===best)found.push(pi)}
   if(!groups.has(best))groups.set(best,new Set());const seen=groups.get(best);for(const pi of found){const cells=order[pi].map(j=>S[j]),[ignore,labels]=flav(G,cells);
    const unlab=Array.from({length:q},(_,x)=>x).filter(x=>!labels.has(x)),avail=Array.from({length:5-labels.size},(_,x)=>x+labels.size);
    for(const swap of permutations(avail)){const cs=new Map(labels);unlab.forEach((c,i)=>cs.set(c,swap[i]));seen.add(cells.reduce((v,i)=>5*v+cs.get(G[ex][i]),0))}
   }
  }
 }
 return [...groups].map(([k,v])=>[k,[...v].sort((a,b)=>a-b)])
}
function singleG(k,a,b){const G=Array.from({length:9},()=>Array(9).fill(-1));function set(i,j,c){G[i][j]=G[j][i]=c}let q=0,code=decode(k,21,5);for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)set(i,j,code[q++]);decode(a,7,5).forEach((c,i)=>set(i,7,c));decode(b,7,5).forEach((c,i)=>set(i,8,c));set(7,8,5);return G}
function greedy(rows){const occ=new Map(),open=new Set();rows.forEach((v,i)=>{if(v.length)open.add(i);for(const k of new Set(v)){if(!occ.has(k))occ.set(k,new Set());occ.get(k).add(i)}});const cover=[];while(open.size){let a=null,c=0;for(let [k,z] of occ)if(z.size>c){c=z.size;a=k}if(c===0)throw Error('incomplete greedy');let got=[...occ.get(a)];cover.push([a,got.length]);for(const i of got){open.delete(i);for(const k of rows[i])occ.get(k).delete(i)}}return cover}
function refinement(G) {
 const n=G.length,k=1+Math.max(...G.flat()),edges=Array.from({length:k},()=>[]);
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)edges[G[i][j]].push([i,j]);
 function classes(values) {const keys=[...new Set(values)].sort(),lookup=new Map(keys.map((key,i)=>[key,i]));return [values.map(key=>lookup.get(key)),keys];}
 function histogram(values){const m={};for(const v of values)m[v]=(m[v]||0)+1;return Object.entries(m).sort().map(a=>a.join(':')).join(',');}
 let V=Array(n).fill(0),C=classes(edges.map(es=>String(es.length)))[0],last,key;
 for(let step=0;step<24;step++){
  const vr=G.map((row,i)=>V[i]+'|'+histogram(row.flatMap((c,j)=>i===j?[]:[C[c]+'_'+V[j]])));
  const cr=edges.map((es,c)=>C[c]+'|'+histogram(es.map(([a,b])=>[V[a],V[b]].sort((a,b)=>a-b).join('_'))));
  const [vn,kv]=classes(vr),[cn,kc]=classes(cr);
  key=JSON.stringify([kv,kc,histogram(vn),histogram(cn)]);V=vn;C=cn;
  if(last===kv.length+kc.length)break;last=kv.length+kc.length;
 }
 return {V,C,key};
}
function isomorphism(A,wa,B,wb) {
 const n=A.length,k=wa.C.length;if(k!==wb.C.length)return null;
 const v=Array(n).fill(-1),used=Array(n).fill(false),c=Array(k).fill(-1),back=Array(k).fill(-1);
 const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>wa.V.filter(t=>t===wa.V[a]).length-wa.V.filter(t=>t===wa.V[b]).length);
 function go(t){if(t===n)return true;const i=order[t];
  for(let h=0;h<n;h++){if(used[h]||wa.V[i]!==wb.V[h])continue;let binds=[],ok=true;
   for(let q=0;q<t;q++){const j=order[q],u=A[i][j],w=B[h][v[j]];if(wa.C[u]!==wb.C[w]||(c[u]>=0&&c[u]!==w)||(back[w]>=0&&back[w]!==u)){ok=false;break}if(c[u]<0){c[u]=w;back[w]=u;binds.push([u,w]);}}
   if(ok){v[i]=h;used[h]=true;if(go(t+1))return true;used[h]=false;v[i]=-1;}
   for(const [u,w] of binds){c[u]=-1;back[w]=-1;}}
  return false;}
 if(!go(0))return null;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(c[A[i][j]]!==B[v[i]][v[j]])throw Error('isomorphism witness failed');
 return v;
}

const makeMap=(roots,rows,mode)=>{const lookup=new Map();for(let r=0;r<roots.length;r++){const G=graph(9,roots[r]),w=refinement(G);if(!lookup.has(w.key))lookup.set(w.key,[]);lookup.get(w.key).push([r,G,w])}const hits=[],miss=[];for(let q=0;q<rows.length;q++){const G=mode===2?matrix(...rows[q]):singleG(...rows[q]),_compact=(()=>{const rename=new Map();for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){let c=G[i][j];if(!rename.has(c))rename.set(c,rename.size);G[i][j]=G[j][i]=rename.get(c)}})(),w=refinement(G);let hit=null;for(const [id,B,r] of (lookup.get(w.key)||[])){const v=isomorphism(G,w,B,r);if(v){hit=[q,id,v];break}}if(hit)hits.push(hit);else miss.push(rows[q])}return {hits,miss}};

function neighbourBank(n,roots){
 const pins=Array.from({length:n+1},(_,i)=>i),order=permutations(pins.slice(0,n)),ep=edgeperms(n),buf=new Int8Array(6),groups=new Map();
 for(let r=0;r<roots.length;r++){
  const w=roots[r],q=Math.max(...w)+1;if(q>5)continue;const G=graph(n+1,w);
  for(let ex=0;ex<n+1;ex++){
   const S=pins.filter(i=>i!==ex),word=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)word.push(G[S[i]][S[j]]);
   let best=Infinity,found=[];for(let pi=0;pi<ep.length;pi++){buf.fill(-1);let k=0,next=0;for(const h of ep[pi]){const c=word[h];if(buf[c]===-1)buf[c]=next++;k=k*5+buf[c]}if(k<best){best=k;found=[pi]}else if(k===best)found.push(pi)}
   if(!groups.has(best))groups.set(best,new Set());const seen=groups.get(best);for(const pi of found){const cells=order[pi].map(j=>S[j]),[ignore,labels]=flav(G,cells);
    const unlab=Array.from({length:q},(_,x)=>x).filter(x=>!labels.has(x)),avail=Array.from({length:5-labels.size},(_,x)=>x+labels.size);
    for(const swap of permutations(avail)){const cs=new Map(labels);unlab.forEach((c,i)=>cs.set(c,swap[i]));seen.add(cells.reduce((v,i)=>5*v+cs.get(G[ex][i]),0))}
   }
  }
 }
 return [...groups].map(([k,v])=>[k,[...v].sort((a,b)=>a-b)])
}
function joinStar(n,k,a,b,c){const G=Array.from({length:n+2},()=>Array(n+2).fill(-1));function edge(i,j,x){G[i][j]=G[j][i]=x}const q=decode(k,n*(n-1)/2,5);let t=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edge(i,j,q[t++]);decode(a,n,5).forEach((x,i)=>edge(i,n,x));decode(b,n,5).forEach((x,i)=>edge(i,n+1,x));edge(n,n+1,c);return G}
function dedupLength(rows,n){const out=new Map();for(let i=0;i<rows.length;i++){const G=graph(n,rows[i]),r=refinement(G);if(!out.has(r.key))out.set(r.key,[]);out.get(r.key).push([i,G,r])}return out}
function glueEight(roots,targets,bank){const q=new Set(),cells=[];for(const [k,V] of bank)for(let a=0;a<V.length;a++)for(let b=a;b<V.length;b++)for(let c=0;c<5;c++){const G=joinStar(6,k,V[a],V[b],c),S=[];for(let d=0;d<6;d++){let B=[];for(let i=0;i<8;i++)if(i!==d)B.push(i);const code=subword(G,B);q.add(code);S.push(code)}cells.push([k,V[a],V[b],c,S])}const small=roots.filter(w=>Math.max(...w)<=4),hit=classifyQuery(small,7,q),candidates=cells.filter(v=>v[4].every(x=>hit.has(x))),ref=dedupLength(targets,8),scope=[];for(const [k,a,b,c] of candidates){const G=joinStar(6,k,a,b,c);const names=new Map();for(let i=0;i<8;i++)for(let j=i+1;j<8;j++){const x=G[i][j];if(!names.has(x))names.set(x,names.size);G[i][j]=G[j][i]=names.get(x)}const wf=refinement(G);let yes=null;for(const [id,F,wt] of ref.get(wf.key)||[]){const chart=isomorphism(G,wf,F,wt);if(chart){yes=[k,a,b,c,id,chart];break}}if(!yes){const w=[];for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)w.push(G[i][j]);const id=targets.length;targets.push(w);if(!ref.has(wf.key))ref.set(wf.key,[]);ref.get(wf.key).push([id,G,wf]);yes=[k,a,b,c,id,[0,1,2,3,4,5,6,7]]}scope.push(yes)}return {roots:small.length,base:bank.length,candidates:cells.length,checkedSevenWords:q.size,retainedSevenWords:hit.size,survivingRows:candidates.length,distinctEight:new Set(scope.map(r=>r[4])).size,scope}}
function sevenCandidates(roots,bank){const S=roots.filter(w=>Math.max(...w)<=4),perms=edgeperms(6),names=new Int8Array(6),atlas=new Set();for(const w of S)for(const p of perms)atlas.add(permword(w,p,names));const cuts=subsets(7,6).filter(v=>v.includes(5)&&v.includes(6)),out=[];let n=0;for(const [k,V] of bank)for(let a=0;a<V.length;a++)for(let b=a;b<V.length;b++)for(let c=0;c<5;c++){n++;const G=joinStar(5,k,V[a],V[b],c);if(cuts.every(s=>atlas.has(subword(G,s))))out.push([k,V[a],V[b],c])}return {sixSources:S.length,localSix:atlas.size,generated:n,out}}
function classifySeven(roots,data){const target=dedupLength(roots,7),miss=new Map(),cases=[],bad=[],orbits=[];for(let z=0;z<data.length;z++){const d=data[z],G=joinStar(5,...d),seen=new Map();for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){let c=G[i][j];if(!seen.has(c))seen.set(c,seen.size);G[i][j]=G[j][i]=seen.get(c)}const w=refinement(G);let hit=null;for(const [r,B,t] of target.get(w.key)||[]){const perm=isomorphism(G,w,B,t);if(perm){hit=[r,perm];break}}if(hit){cases.push([...d,...hit]);continue}if(!miss.has(w.key))miss.set(w.key,[]);const b=miss.get(w.key);for(const [id,H,t] of b){let pm=isomorphism(G,w,H,t);if(pm){hit=[id,pm];break}}if(!hit){const id=orbits.length,pat=[];for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)pat.push(G[i][j]);b.push([id,G,w]);orbits.push(pat);hit=[id,[0,1,2,3,4,5,6]]}bad.push([...d,...hit])}const p=edgeperms(7),buf=new Int8Array(6),targets=orbits.map(w=>{const k=permword(w,p[0],buf);return canonWord(k,7,p,buf)});return {cases,bad,orbits,targets}}
function looseNine(roots7,roots8,kept5){const rejected=new Set();const B=baseBank(roots7),A=singleBank(roots8),C=new Map(kept5),ch={1:subsets(9,5).filter(s=>s.includes(7)&&s.includes(8)),2:subsets(9,5).filter(s=>s.includes(7)&&s.includes(8)||s.includes(5)&&s.includes(6))},out={1:[],2:[]},total={1:0,2:0};function record(s,row){total[s]++;const G=s===1?singleG(...row):matrix(...row);const q=fiveObstruction(G,ch[s],C);if(q<0)out[s].push(row);else rejected.add(q)}sweep(B,(k,v,m)=>categories(m,[],e=>record(2,[k,v,e])));for(const[k,V]of A)for(let i=0;i<V.length;i++)for(let j=i;j<V.length;j++)record(1,[k,V[i],V[j]]);return {total,out,rejected:[...rejected]}}
function palette(code,len){let m=0;for(let i=0;i<len;i++){m=Math.max(m,code%6);code=Math.floor(code/6)}return m+1}
function costlyCover(R,missing){const m=new Map(missing),cuts={1:subsets(9,6).filter(s=>s.includes(7)&&s.includes(8)),2:subsets(9,6).filter(s=>s.includes(5)&&s.includes(6)||s.includes(7)&&s.includes(8))},ob=[],free=new Set();let under=0,passed=0;for(const n of [2,1])for(const row of R[n]){const G=n===1?singleG(...row):matrix(...row),k=[...new Set(cuts[n].map(s=>m.get(subword(G,s))).filter(x=>x!==undefined))];if(!k.length){passed++;continue}const cheap=k.find(v=>palette(v,15)<=5);if(cheap!==undefined){free.add(cheap);under++;continue}ob.push(k)}return {passed,freeRows:under,free:[...free],costly:greedy(ob).map(x=>x[0]),expensiveRows:ob.length}}
const dir=process.argv[2],file=process.argv[3];if(!dir)throw Error('supply primary certificates directory and optional output');const read=n=>JSON.parse(readFileSync(join(dir,'L'+n+'.json'),'utf8')).patterns,[r5,r6,r7,r8,r9]=[5,6,7,8,9].map(read);const raw7=sevenCandidates(r6,neighbourBank(5,r6));const chart7=classifySeven(r7,raw7.out),coarse7=r7.filter(w=>Math.max(...w)<=4).concat(chart7.orbits),coarse8=r8.filter(w=>Math.max(...w)<=4);glueEight(coarse7,coarse8,neighbourBank(6,coarse7));const stage=looseNine(coarse7,coarse8,[...allFiveWords(r5)]),cuts={1:subsets(9,6).filter(s=>s.includes(7)&&s.includes(8)),2:subsets(9,6).filter(s=>s.includes(7)&&s.includes(8)||s.includes(5)&&s.includes(6))},q=new Set();for(const mode of [1,2])for(const row of stage.out[mode]){const G=mode===1?singleG(...row):matrix(...row);for(const s of cuts[mode])q.add(subword(G,s))}const hit=classifyQuery(r6,6,q),bad=new Map(),buf=new Int8Array(6),perms=edgeperms(6);for(const k of q)if(!hit.has(k))bad.set(k,canonWord(k,6,perms,buf));const maps={};for(const mode of [1,2]){const rows=stage.out[mode].filter(row=>{const G=mode===1?singleG(...row):matrix(...row);return cuts[mode].every(v=>!bad.has(subword(G,v)))});const z=makeMap(r9,rows,mode);if(z.miss.length)throw Error('unmapped physical row');maps[mode]=z.hits.map(([i,id,perm])=>[rows[i],id,perm])}const reduction=costlyCover(stage.out,[...bad]);const o={six:1620,coarseSeven:coarse7.length,coarseEight:coarse8.length,raw:stage.total,afterFive:[stage.out[1].length,stage.out[2].length],afterSix:[maps[1].length,maps[2].length],image:new Set([...maps[1],...maps[2]].map(r=>r[1])).size,costly:reduction.costly,free:reduction.free,maps};if(o.coarseSeven!==429||o.coarseEight!==169||o.image!==470||o.costly.length!==165)throw Error('unexpected closure');if(file)writeFileSync(file,JSON.stringify(o)+'\n');console.log(JSON.stringify({...o,costly:o.costly.length,free:o.free.length,maps:undefined}));