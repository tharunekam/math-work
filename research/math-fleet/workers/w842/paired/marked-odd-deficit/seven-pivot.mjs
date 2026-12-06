const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
function comb(n,k){const out=[];function go(i,a){if(a.length===k){out.push(a);return}for(let j=i;j<=n-k+a.length;j++)go(j+1,[...a,j]);}go(0,[]);return out}
function perms(n){const out=[];function go(a,mask){if(a.length===n){out.push(a);return}for(let i=0;i<n;i++)if(!(mask>>i&1))go([...a,i],mask|1<<i)}go([],0);return out}
function supports(n){const edges=comb(n,2), ps=perms(n), pe=ps.map(p=>edges.map(([a,b])=>edges.findIndex(([i,j])=>i===Math.min(p[a],p[b])&&j===Math.max(p[a],p[b])))),seen=new Uint8Array(1<<edges.length),out=[];
const subsets=Array.from({length:1<<n},(_,mask)=>edges.reduce((a,[i,j],t)=>a|(((mask>>i&1)&&(mask>>j&1)?1:0)<<t),0));
for(let m=0;m<seen.length;m++){if(seen[m])continue;const es=[],ns=Array.from({length:n},()=>[]);for(let e=0;e<edges.length;e++)if(m>>e&1){es.push(e);const [i,j]=edges[e];ns[i].push(j);ns[j].push(i)}if(ns.some(ne=>ne.length<1||ne.length>3))continue;
if(ns.some((ne,i)=>ne.length===3&&ne.some(j=>ns[j].some(k=>ne.includes(k)))))continue;
if(subsets.reduce((n,t)=>n+((t&m)===0),0)%2===0)continue;
for(const p of pe){let im=0;for(const e of es)im|=1<<p[e];seen[im]=1}out.push(es.map(i=>edges[i]))}return out}
function search(n,groups,r,es,maxDef,limitNodes){
const marks=groups.map((_,i)=>groups[i]), nm=1+Math.max(...marks), z=r?0:nm, first=nm+(r?0:1), k=maxDef; 
const nei=Array.from({length:n},()=>[]), ed=comb(n,2),vmap=Array.from({length:n},()=>new Int8Array(n)), fix=new Int16Array(ed.length).fill(-1);
ed.forEach(([i,j],e)=>{vmap[i][j]=vmap[j][i]=e;if(marks[i]===marks[j])fix[e]=marks[i]});
for(let [a,b] of es){a+=r;b+=r;if(marks[a]===marks[b])return null;fix[vmap[a][b]]=z;nei[a].push(b);nei[b].push(a)}
for(let a=r;a<n;a++){if(new Set(nei[a].map(i=>marks[i])).size!==nei[a].length)return null;for(let i=0;i<nei[a].length;i++)for(let j=0;j<i;j++){const e=vmap[nei[a][i]][nei[a][j]];if(fix[e]===z)continue;if(fix[e]>=0&&fix[e]!==marks[a])return null;fix[e]=marks[a]}}
const tests=[];for(let m=1;m<1<<n;m++){const sz=pop(m);if(sz<3)continue;const ids=[];let bm=0;for(let i=0;i<n;i++)if(m>>i&1)bm|=1<<marks[i];for(let e=0;e<ed.length;e++){const [i,j]=ed[e];if((m>>i&1)&&(m>>j&1)){if(fix[e]<0)ids.push(e);else bm|=1<<fix[e]}}const parity=(sz*(sz+1)/2+(sz===n?1:0))%2;if(!ids.length){if((pop(bm)&1)!==parity)return null;}else tests.push({ids,bm,parity})}
const unknown=ed.map((v,i)=>i).filter(i=>fix[i]<0),sOrder=[];while(unknown.length){let best=-1,val=-1;for(let ix=0;ix<unknown.length;ix++){let sc=0;for(const u of tests){if(!u.ids.includes(unknown[ix]))continue;let left=0;for(let i of u.ids)if(!sOrder.includes(i))left++;sc+=1/(left*left*left*left)}if(sc>val){best=ix;val=sc}}sOrder.push(...unknown.splice(best,1))}
const posT=sOrder.map(()=>[]);for(let u of tests)posT[Math.max(...u.ids.map(i=>sOrder.indexOf(i)))].push(u);
let nodes=0, answer=null,overflow=false;function rec(t,used){if(answer||overflow)return;if(++nodes>limitNodes){overflow=true;return}if(t===sOrder.length){answer={n,marks,colors:[...fix],edges:ed,palette:used,deficit:n*(n+1)/2-used,pivot:z};return}const e=sOrder[t],[i,j]=ed[e];for(let c=0;c<Math.min(used+1,k);c++){if(c===marks[i]||c===marks[j]||c===z)continue;fix[e]=c;let ok=true;for(const u of posT[t]){let mask=u.bm;for(const id of u.ids)mask|=1<<fix[id];if((pop(mask)&1)!==u.parity){ok=false;break}}if(ok)rec(t+1,Math.max(c+1,used));if(answer||overflow)break}fix[e]=-1}rec(0,first);return{nodes,answer,overflow}}
function patterns(n,r){const out=[],g=Array(n).fill(-1);for(let i=0;i<r;i++)g[i]=0;function go(c){const i=g.indexOf(-1);if(i<0){out.push([...g]);return}g[i]=c;go(c+1);for(let j=i+1;j<n;j++)if(g[j]===-1){g[j]=c;go(c+1);g[j]=-1}g[i]=-1}go(r?1:0);return out}
function run(n,r,x1,x2,cs,threshold,limitNodes){const out={n,r,x1,x2,total:0,feasible:0,nodes:0,over:[],answer:null};const pats=patterns(n,r);for(let id=x1;id<Math.min(x2,cs.length);id++){const h=cs[id];for(let ig=0;ig<pats.length;ig++){out.total++;let q=search(n,pats[ig],r,h,threshold,limitNodes);if(!q)continue;out.feasible++;out.nodes+=q.nodes;if(q.overflow)out.over.push([id,ig]);if(q.answer){out.answer=q.answer;return out}}}return out}
const sixAndSeven = [];
for (const r of [0, 1, 2]) {
  const n = 7;
  const graphs = supports(n-r);
  const result = run(n, r, 0, graphs.length, graphs, 15, 20000000);
  if (result.answer || result.over.length) throw Error("seven-anchor check");
  sixAndSeven.push({marked: r, graphs: graphs.length, models: result.total,
    compatible: result.feasible, nodes: result.nodes});
}
console.log(JSON.stringify(sixAndSeven,null,2));
