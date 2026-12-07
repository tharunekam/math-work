import { verifiedBoards } from '../forbidden/independent.mjs';
import { readFileSync } from 'node:fs';

function resourceStudy(boards){
function pop(x){let r=0;for(;x;x&=x-1)r++;return r;}
function allPaths(g,u,lengths){let out=0;const max=Math.max(...lengths);function go(v,used,a){if(lengths.includes(a))out|=1<<v;if(a===max)return;for(let rest=g[v]&~used;rest;rest&=rest-1){const b=rest&-rest;go(31-Math.clz32(b),used|b,a+1)}}go(u,1<<u,0);return out;}
function calc(g){const n=g.length,slots=21-n,d=g.map(pop),high=d.reduce((mask,size,i)=>mask|(size>=4?1<<i:0),0),piv=[],collision={};for(let i=2;i<n;i++)if(d[i]<3){const possibles=allPaths(g,i,[3,7,15]);let count=0;for(let j=2;j<n;j++)if(i!==j&&!(g[i]>>j&1)&&!(possibles>>j&1)&&!(d[j]>=3&&(g[j]&(high|3))))count++;const demand=Math.max(0,3-d[i]-count);if(demand)piv.push([i,demand]);}
for(const [i]of piv)collision[i]=allPaths(g,i,[2,6,14]);
let clique=0;for(let bits=0;bits<(1<<piv.length);bits++){let cover=0,order=0,ok=true;for(let k=0;k<piv.length&&ok;k++)if(bits>>k&1){const[i,need]=piv[k];if(cover&~collision[i])ok=false;else{cover|=1<<i;order+=need;}}if(ok)clique=Math.max(clique,order);}
let calls=0;const fresh=Array(slots).fill(0),shared=g.map(()=>0), graph=[...g,...Array(slots).fill(0)];piv.sort((a,b)=>b[1]-a[1]||pop(collision[b[0]])-pop(collision[a[0]]));
function allocate(k){calls++;if(k===piv.length)return true;const [i,need]=piv[k];function choose(j,remain,vertices){if(!remain){const old=shared[i];shared[i]|=vertices;for(let b=vertices;b;b&=b-1){const v=31-Math.clz32(b&-b);shared[v]|=1<<i;}const ok=allocate(k+1);shared[i]=old;for(let b=vertices;b;b&=b-1){const v=31-Math.clz32(b&-b);shared[v]&=~(1<<i);}return ok;}for(let v=j;v<=slots-remain;v++){if(fresh[v]&collision[i]||fresh[v]&vertices||fresh[v]&shared[i])continue;const old=fresh[v],j=n+v;if(old && (allPaths(graph,j,[3,7,15]) & 1<<i))continue;fresh[v]|=1<<i;graph[i]|=1<<j;graph[j]|=1<<i;const yes=choose(v+1,remain-1,vertices|old);graph[i]&=~(1<<j);graph[j]&=~(1<<i);fresh[v]=old;if(yes)return true;if(!old)break;}return false;}return choose(0,need,0);}
const ok=clique<=slots&&allocate(0);return {slots,clique,ok,calls,pivots:piv.length};}
const decisions=boards.map(({g})=>calc(g)),close=decisions.flatMap((d,i)=>d.ok?[]:[i]),base=decisions.flatMap((d,i)=>d.clique>d.slots?[i]:[]);function reduced(set){let skip=Infinity,n=0;for(let i=0;i<boards.length;i++){if(boards[i].depth>skip)continue;skip=Infinity;n++;if(set.has(i))skip=boards[i].depth;}return n;}return {boards:boards.length,clique:base.length,global:close.length,cut_nodes:reduced(new Set(close)),clique_tree:reduced(new Set(base)),extra:close.filter(n=>!base.includes(n)),calls:decisions.reduce((s,d)=>s+d.calls,0),close,base};}

const actual=resourceStudy(verifiedBoards);
const wanted=JSON.parse(readFileSync(new URL('./physical.json', import.meta.url),'utf8'));
if (JSON.stringify(actual)!==JSON.stringify(wanted)) throw Error('physical resource inventory changed');
console.log(JSON.stringify({boards:actual.boards, removed_by_clique:actual.boards-actual.clique_tree, removed_by_completion:actual.boards-actual.cut_nodes, additional_closures:actual.extra}));
