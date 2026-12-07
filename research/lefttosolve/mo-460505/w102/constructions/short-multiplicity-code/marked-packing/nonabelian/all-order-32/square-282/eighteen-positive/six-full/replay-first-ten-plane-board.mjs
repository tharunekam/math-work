import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';

function geometry(d) {
 const N=3**d, sums=new Uint8Array(81*81), opposite=new Uint16Array(N), norm=new Uint16Array(N);
 for(let x=0;x<81;x++)for(let y=0;y<81;y++)sums[x*81+y]=(x%3+y%3)%3+3*sums[(x/3|0)*81+(y/3|0)];
 const add=(x,y)=>sums[(x%81)*81+y%81]+81*sums[(x/81|0)*81+(y/81|0)];
 for(let k=0;k<N;k++){opposite[k]=add(k,k);norm[k]=Math.min(k,opposite[k]);}
 function sec(a,b){return [norm[add(a,b)],norm[add(a,opposite[b])]];}
 function plane(q){let S=new Set(q);for(let i=0;i<4;i++)for(let j=0;j<i;j++)for(const v of sec(q[i],q[j]))S.add(v);if(S.size!==13)throw Error('nonquadrangle');return {q,ord:[...S].filter(p=>!q.includes(p))};}
 function fourth(a,b,c){let q=[];for(let bb of [b,opposite[b]])for(let cc of [c,opposite[c]])q.push(norm[add(add(a,bb),cc)]);return q;}
 return {N,norm,opposite,add,sec,plane,fourth};
}

function validateBoard(b,G){const X=[...b.maxima,...b.lights],Q=b.pair_planes.map(q=>G.plane(q)),K=[...new Set([...X,...b.pair_planes.flat()])],cap=new Set(K);if(K.length!==22||!b.pair_planes.every(q=>q.filter(v=>b.maxima.includes(v)).length===2))throw Error('wrong root');for(let i=0;i<K.length;i++)for(let j=0;j<i;j++)if(G.sec(K[i],K[j]).some(y=>cap.has(y)))throw Error('not cap');for(let i=0;i<10;i++){if(Q[i].ord.some(v=>cap.has(v)))throw Error('extra positive in plane');for(let j=0;j<i;j++)if(Q[i].ord.some(v=>Q[j].ord.includes(v))||Q[i].q.filter(v=>Q[j].q.includes(v)).length>1)throw Error('bad pair plane intersection');}return Q;}

function allOmissions(X,planes,G) {
 const H=X.slice(0,5),L=X.slice(5),Y=[...new Set(planes.flatMap(p=>p.q).filter(y=>!X.includes(y)))];
 let forced=[],can=[],count=[],clause=Array.from({length:13},()=>Array.from({length:5},()=>new Uint8Array(13))),cuts=[];
 const owned=Array.from({length:G.N},()=>-1);for(let n=0;n<planes.length;n++)for(const o of planes[n].ord)owned[o]=n;
 let mandatory=[];for(let i=0;i<5;i++){for(let j=i+1;j<5;j++)mandatory.push([H[i],H[j]]);for(let y of Y)mandatory.push([H[i],y]);}
 const occ=Array.from({length:G.N},()=>[]);for(const e of mandatory){for(const o of G.sec(...e))occ[o].push(e);}
 for(let l=0;l<13;l++){let lp=L[l],fx=0,pro=0;let d=planes.filter(p=>p.q.includes(lp)).length;count[l]=2-d;if(count[l]<0)return [];
 for(let i=0;i<5;i++){let h=H[i],n=planes.findIndex(a=>a.q.includes(h)&&a.q.includes(lp));if(n>=0){pro|=1<<i;continue;}
 const cross=G.sec(h,lp);if(cross.some(o=>owned[o]>=0||occ[o].length))fx|=1<<i;
 }forced[l]=fx;can[l]=pro;if((fx&pro)!==0)return [];}
 for(let l=0;l<13;l++)for(let m=l+1;m<13;m++)for(let i=0;i<5;i++)for(let j=0;j<5;j++){
 if(i===j||!G.sec(H[i],L[l]).some(o=>G.sec(H[j],L[m]).includes(o)))continue;
 if(planes.some(p=>[H[i],H[j],L[l],L[m]].every(x=>p.q.includes(x))))continue;
 clause[l][i][m]|=1<<j;clause[m][j][l]|=1<<i;}
 const pop=x=>{let c=0;while(x){x&=x-1;c++}return c;};const opts=L.map((_,l)=>{let A=[];for(let s=0;s<32;s++)if(pop(s)===count[l]&&!(s&can[l])&&(s&forced[l])===forced[l])A.push(s);return A;});
 if(opts.some(x=>!x.length))return [];const order=L.map((_,i)=>i).sort((a,b)=>opts[a].length-opts[b].length),result=new Int8Array(13).fill(-1),used=new Uint8Array(5);
 const solutions=[];function dfs(j){if(j===13){if([...used].every(n=>n===2))solutions.push([...result]);return false;}let l=order[j];for(let opt of opts[l]){
 let okay=true;for(let i=0;i<5;i++){if(opt>>i&1){if(used[i]===2)okay=false;}else for(let k=0;k<j;k++){let m=order[k];if(clause[l][i][m]&~result[m])okay=false;}}if(!okay)continue;
 result[l]=opt;for(let h=0;h<5;h++)used[h]+=(opt>>h)&1;if(dfs(j+1))return true;for(let h=0;h<5;h++)used[h]-=(opt>>h)&1;result[l]=-1;}
 return false;}dfs(0);return solutions;
}

function fixedStarPool(X,sets,omits,G) {
 const H=X.slice(0,5),L=X.slice(5),K=[...new Set([...X,...sets.flatMap(q=>q.q)])].sort((a,b)=>a-b),Y=K.filter(y=>!X.includes(y));
 let charged=new Uint8Array(G.N),cap=new Uint8Array(G.N),all=new Uint8Array(G.N);
 for(const v of K)cap[v]=1;for(let a=0;a<K.length;a++)for(let b=0;b<a;b++)for(const o of G.sec(K[a],K[b]))cap[o]=1;
 for(let q of sets)for(const o of q.ord){charged[o]=1;all[o]=1;}
 for(let i=0;i<5;i++){for(let j=i+1;j<5;j++)for(let o of G.sec(H[i],H[j]))all[o]=1;
 for(let l=0;l<13;l++)if(!(omits[l]>>i&1))for(let o of G.sec(H[i],L[l]))all[o]=1;
 for(let y of Y)for(let o of G.sec(H[i],y))all[o]=1;}
 let pool=[],pivots=[];for(let y=1;y<G.N;y++)if(G.norm[y]===y&&!cap[y]&&!all[y]){
 if(H.every(h=>G.sec(h,y).every(o=>!all[o])))pool.push(y);
 if(K.every(v=>G.sec(v,y).every(o=>!all[o])))pivots.push(y);}
 let by=[];for(const z of pivots){let radial=new Uint8Array(G.N);radial[z]=1;for(const v of K)for(const o of G.sec(z,v))radial[o]=1;
 const vs=pool.filter(y=>!radial[y]&&G.sec(z,y).every(o=>!all[o]&&!radial[o])&&H.every(h=>G.sec(h,y).every(o=>!radial[o])));
 by.push([z,vs]);}
 return {K,Y,pool,by};
}

function starBase(X,base,omits,z,G,D) {
 const H=X.slice(0,5),L=X.slice(5),old=[...new Set([...X,...base.flatMap(q=>q.q)])],K=new Set(old),all=new Set([...old,...D]),ids=new Map(H.map((n,i)=>[n,i])),lids=new Map(L.map((n,i)=>[n,i])),initial=new Set(old.filter(x=>!X.includes(x))),charged=new Set(base.flatMap(q=>q.ord)),required=[],open=[];
 for(let i=0;i<5;i++){for(let j=0;j<i;j++)required.push([H[i],H[j]]);for(let j=0;j<13;j++)if(!(omits[j]>>i&1)){required.push([H[i],L[j]]);if(!base.some(s=>s.q.includes(H[i])&&s.q.includes(L[j])))open.push([i,j]);}for(let y of initial)required.push([H[i],y]);}
 const oldLines=new Map();for(const edge of required){for(const o of G.sec(...edge)){if(!oldLines.has(o))oldLines.set(o,[]);oldLines.get(o).push(edge);}}
 let rad=new Set(old.flatMap(v=>G.sec(z,v)));let qs=[],seen=new Set();
 for(const [i,j]of open){const h=H[i],l=L[j];for(const a of all){if(a===l||ids.has(a))continue;
 for(const b of G.fourth(h,l,a)){if(a>=b||ids.has(b)||!all.has(b))continue;
 const q=[h,l,a,b],key=q.slice().sort((a,b)=>a-b).join(',');if(seen.has(key))continue;seen.add(key);
 const low=q.slice(1).filter(v=>lids.has(v)),heavy=q.slice(1).filter(v=>!lids.has(v));if(low.some(v=>omits[lids.get(v)]>>i&1||base.some(s=>s.q.includes(v)&&s.q.includes(h))))continue;
 const S=G.plane(q);if(S.ord.some(v=>charged.has(v)||K.has(v)||v===z||rad.has(v)))continue;
 // Disjoint from every previously forced secant within the candidate's ordinary set, except its own edges.
 if(S.ord.some(v=>(oldLines.get(v)||[]).some(([u,w])=>!q.includes(u)||!q.includes(w))))continue;
 if(heavy.some(y=>H.some(g=>g!==h&&G.sec(g,y).some(v=>S.ord.includes(v))))||heavy.some(y=>G.sec(z,y).some(v=>S.ord.includes(v))))continue;
 if(heavy.length===2){let [y,v]=heavy;if(H.some((h,i)=>H.some((g,j)=>i<j&&G.fourth(h,g,y).includes(v)))||H.some(h=>G.fourth(h,z,y).includes(v)))continue;}
 const eids=low.map(v=>open.findIndex(([k,t])=>k===i&&L[t]===v));if(eids.includes(-1))throw Error('unknown light edge');
 qs.push({q:S.q,ord:S.ord,marks:heavy,edges:eids,h:i});
 }}}
 const occ=open.map((_,id)=>qs.filter(s=>s.edges.includes(id)).length);
 return {open,qs,occ};
}

function searchLightStars(X,initial,base,z,G,input,limits={nodes:1500,seed:1}) {
 const H=X.slice(0,5),known=new Set([...X,...initial]),qs=input.qs,needed=input.open.length;
 const rootHeavy=new Set(initial),N=qs.length,idx=new Map(),vpool=[...new Set(qs.flatMap(s=>s.marks))],hsec=new Map(),rad=new Map();
 for(const y of vpool){hsec.set(y,H.map(h=>G.sec(h,y)));rad.set(y,G.sec(z,y));}
 function badQ(y,p){return p.ord.includes(y)||rad.get(y).some(o=>p.ord.includes(o))||hsec.get(y).some((ls,i)=>!(p.h===i&&p.q.includes(y))&&ls.some(o=>p.ord.includes(o)));}
 const pairMaps=new Map();function conflict(y,v){if(y===v)return false;let a=Math.min(y,v),b=Math.max(y,v),key=a*G.N+b;if(pairMaps.has(key))return pairMaps.get(key);
 let bad=G.sec(y,v).some(o=>o===z||known.has(o))||H.some((h,i)=>H.some((g,j)=>i<j&&G.fourth(h,g,y).includes(v))||G.fourth(h,z,y).includes(v));pairMaps.set(key,bad);return bad;}
 const candidates=input.open.map((_,j)=>qs.map((s,i)=>s.edges.includes(j)?i:-1).filter(i=>i>=0));
 const prior=new Set(base.flatMap(q=>q.ord)),oldRad=new Set([...known].flatMap(v=>G.sec(z,v))),allEdges=(1<<needed)-1;
 for(const q of qs)q.em=q.edges.reduce((a,k)=>a|1<<k,0);
 let nodes=0,best={n:0},exact=null,stopped=false;const cached=Array.from({length:N},()=>new Map());
 function pairOK(i,j){if(j<i)return pairOK(j,i);if(cached[i].has(j))return cached[i].get(j);
 let p=qs[i],q=qs[j],good=!(p.em&q.em)&&p.q.filter(v=>q.q.includes(v)).length<=1&&!p.ord.some(v=>q.ord.includes(v)||q.q.includes(v))&&!q.ord.some(v=>p.q.includes(v));
 if(good)good=!p.marks.some(y=>badQ(y,q)||q.marks.some(v=>conflict(y,v)))&&!q.marks.some(y=>badQ(y,p));cached[i].set(j,good);return good;}
 const pop=x=>{let c=0;while(x){x&=x-1;c++}return c;};
 function visit(chosen,edges,heavy,u,active){if(nodes++>=limits.nodes){stopped=true;return;}
 let n=pop(edges);if(n>best.n){best={n,chosen:chosen.slice(),heavy:[...heavy],u,nodes};}if(edges===allEdges){exact=best;return;}
 let choices=null;for(let k=0;k<needed;k++)if(!(edges>>k&1)){let opts=candidates[k].filter(i=>active[i]);if(!opts.length)return;if(choices===null||opts.length<choices.length)choices=opts;}
 function order(id){let q=qs[id];return (q.marks.filter(v=>!heavy.has(v)).length*3-q.edges.length*2)*1000+((id*1103515245+limits.seed*997)%997);}
 choices.sort((a,b)=>order(a)-order(b));
 for(const i of choices){let q=qs[i],t=u+q.edges.length*(q.edges.length-1)/2;if(t>4)continue;const nh=new Set([...heavy,...q.marks]);if(nh.size>21)continue;
 let clash=false,hs=[...nh],rs=new Set([...oldRad,...hs.flatMap(y=>rad.get(y)||G.sec(z,y))]),ps=[...base,...chosen.map(i=>qs[i]),q],cells=new Set([...prior,...chosen.flatMap(i=>qs[i].ord),...q.ord]),miss=0;
 for(let j=0;j<hs.length&&!clash;j++)for(let k=0;k<j;k++){let y=hs[j],v=hs[k],line=G.sec(y,v);if(line.some(p=>nh.has(p))){clash=true;break;}
 if(!ps.some(q=>q.q.includes(y)&&q.q.includes(v))&&line.some(p=>cells.has(p)||rs.has(p))&&++miss>4-t){clash=true;break;}}
 if(clash)continue;const next=active.slice();for(let j=0;j<N;j++)if(next[j]&&!pairOK(i,j))next[j]=0;visit([...chosen,i],edges|q.em,nh,t,next);if(exact||stopped)return;}
 }
 visit([],0,rootHeavy,0,new Uint8Array(N).fill(1));return {best,exact,stopped,nodes};
}

function boardSweep(j0,j1,base,X,patterns,geom,star,solver,fixed,opts={nodes:20000}){const records=[];for(let j=j0;j<j1;j++){const o=patterns[j],p=fixed(X,base,o,geom);let good=[],n=0,max=0;for(let [z,d]of p.by){if(d.length+ p.Y.length<21){good.push([z,d.length,0,0,0,0,'domain']);continue;}const model=star(X,base,o,z,geom,d),r=solver(X,p.Y,base,z,geom,model,{nodes:opts.nodes,seed:1});n+=r.nodes;max=Math.max(max,r.best.n);good.push([z,d.length,model.qs.length,r.nodes,r.best.n,r.best.heavy?.length||0,r.exact?'complete':r.stopped?'limited':'excluded']);}records.push({index:j,omitted:o,underlying_heavy_count:p.Y.length,unpointed_pool:p.pool.length,pivots:good,maximum_edges:max});}return records;}

const dir=path.dirname(fileURLToPath(import.meta.url));
const board=JSON.parse(fs.readFileSync(path.join(dir,'first-ten-plane-board.json'),'utf8'));
const X=[...board.maxima,...board.lights],G=geometry(7),base=validateBoard(board,G),patterns=allOmissions(X,base,G);
const reference=JSON.parse(fs.readFileSync(path.join(dir,'first-ten-plane-receipt.json'),'utf8'));
const start=Number(process.argv[2]||0), stop=Number(process.argv[3]||patterns.length);
if(!Number.isInteger(start)||!Number.isInteger(stop)||start<0||stop>patterns.length||start>=stop||patterns.length!==40)throw Error('invalid slice');
let total=0,nodes=0;
for(let j=start;j<stop;j++){
 const [r]=boardSweep(j,j+1,base,X,patterns,G,starBase,searchLightStars,fixedStarPool);
 if(JSON.stringify(r)!==JSON.stringify(reference[j]))throw Error('receipt mismatch for assignment '+j);
 if(r.pivots.some(p=>p[6]!=='excluded'))throw Error('unfinished slice');
 total+=r.pivots.length;nodes+=r.pivots.reduce((a,p)=>a+p[3],0);console.log(j,r.pivots.length,r.maximum_edges);
}
console.log('PASS',stop-start,'omission assignments',total,'pointed cases',nodes,'complete search nodes');
