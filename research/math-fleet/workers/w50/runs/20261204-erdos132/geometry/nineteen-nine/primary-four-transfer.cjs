function permutationsAgree(g,h){
 const n=g.length;if(h.length!==n)return false;const count=x=>{let v=0;while(x){v++;x&=x-1;}return v;};
 const deg=g.map(count),other=h.map(count);if(deg.slice().sort().join()!==other.slice().sort().join())return false;
 const cand=g.map((x,i)=>Array.from({length:n},(_,j)=>j).filter(j=>deg[i]===other[j]));
 const order=Array.from({length:n},(_,j)=>j).sort((a,b)=>cand[a].length-cand[b].length||deg[b]-deg[a]);
 const map=[];function assign(k,used){if(k===n)return true;const u=order[k];for(const v of cand[u])if(!(used>>v&1)){
  let ok=true;for(let z=0;z<k;z++){const p=order[z];if(((g[u]>>p)&1)!==((h[v]>>map[p])&1)){ok=false;break;}}
  if(ok){map[u]=v;if(assign(k+1,used|1<<v))return true;}
 }return false;}return assign(0,0);
}
function setup(excluded=[197]){
 const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');const n=10;
 const family=graphOrbits(n,8,n).map((e,i)=>({e,i})).filter(r=>!excluded.includes(r.i)&&coverAtMost(r.e,5)&&!coverAtMost(r.e,4)).map(({i,e})=>{
  const g=Array(n).fill(0);for(const [a,b] of e){g[a]|=1<<b;g[b]|=1<<a;}return {i,g};});
 const T=Array.from({length:16},(_,j)=>j|((15^j)<<4)),pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
 const cache=new Map();function allowable(g){let key=g.join(',');if(cache.has(key))return cache.get(key);let f=family.filter(q=>permutationsAgree(g,q.g)).map(r=>r.i);cache.set(key,f);return f;}
 const standard=Array.from({length:8},(_,i)=>(1<<i)|(1<<((i+3)%8)));
 function check(H,masks,forest,layout={H:standard,signed:T}){const adj=Array(19).fill(0),add=(i,j)=>{adj[i]|=1<<j;adj[j]|=1<<i;};
  for(let i=0;i<layout.H.length;i++)if(H>>i&1){const e=layout.H[i];add(31-Math.clz32(e&-e),31-Math.clz32(e));}masks.forEach((v,j)=>{for(let k=0;k<8;k++)if(v>>k&1)add(k,8+j);});for(const [a,b]of forest)add(8+a,8+b);
  for(let i=0;i<19;i++)for(let j=i+1;j<19;j++)if(pop(adj[i]&adj[j])>2)return null;
  const tr=[];for(const t of layout.signed){const B=t|524032,active=Array.from({length:19},(_,i)=>i).filter(i=>(B>>i&1)&&(adj[i]&B));
   if(active.length!==10)return null;let g=active.map(i=>active.reduce((m,v,k)=>m|(((adj[i]>>v)&1)<<k),0));
   let ok=allowable(g);if(!ok.length)return null;tr.push(ok);
  }return tr;
 }return {check,T,pop};
}
function oneEdge(){const {check,pop}=setup(),record=[],rules={raw:0,density:0,passed:0};
 for(const h of [255,...Array.from({length:8},(_,i)=>255^(1<<i))])for(const u of [0,16,32,48])for(const v of [0,1,2,3]){
  rules.raw++;if(pop(h)+8+pop(u)+pop(v)+1<20)continue;rules.density++;
  const masks=[u,v,0,...Array.from({length:8},(_,i)=>1<<i)],t=check(h,masks,[[0,1]]);if(t){rules.passed++;record.push({h,u,v,t});}
 }return {rules,record};
}
module.exports={setup,oneEdge};
if(require.main===module)console.log(JSON.stringify(oneEdge()));