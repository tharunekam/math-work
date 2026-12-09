'use strict';
const {makeGrade}=require('./thirteen-secondary-diameters.js');
function canonical(s){const n=s.length,v=[...s].reverse().join('');for(const w of [s,v])for(let j=0;j<n;j++)if(w.slice(j)+w.slice(0,j)<s)return false;return true;}
function run(n,budget=1,threeSteps=true,physicalPaths=false){
 const colors=(17-n)/2;if(![9,11,13].includes(n))throw Error('odd regular-order diameter cycle expected');
 const p=[],id=Array.from({length:n},()=>[]);for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){id[a][b]=id[b][a]=p.length;p.push([a,b]);}
 const V=i=>((i%n+n)%n)*(n>>1)%n,E=(i,h)=>id[V(i)][V(i+h)],w=Array.from({length:n},(_,i)=>E(i,1)).sort((a,b)=>a-b);
 const f=makeGrade(n,null,budget,physicalPaths),closed={},open=[];let necklaces=0,ordered=0;
 for(let c=0;c<colors**n;c++){const s=c.toString(colors).padStart(n,'0');if(!canonical(s))continue;necklaces++;
  const a=i=>Number(s[(i+n)%n]),seed=p.map(()=>63);for(const j of w)seed[j]=128;
  for(let i=0;i<n;i++)seed[E(i-1,2)]=1<<a(i);
  if(threeSteps){const pairs=Array.from({length:n},(_,i)=>[a(i+1),a(i+2)].sort((x,y)=>x-y)),keys=[...new Set(pairs.map(t=>t.join(',')))],values=keys.map(t=>t.split(',').map(Number));
   const lo=values.map(()=>1),hi=values.map(()=>colors);
   for(let j=0;j<values.length;j++)for(let u=0;u<values.length;u++)for(let v=0;v<values.length;v++)if(u!==v&&values[u].every((x,k)=>x>=values[v][k])){lo[v]=Math.max(lo[v],lo[u]+1);hi[u]=Math.min(hi[u],hi[v]-1);}
   if(lo.some((v,j)=>v>hi[j]))continue;
   for(let i=0;i<n;i++){const j=keys.indexOf(pairs[i].join(','));let mask=0;for(let t=lo[j];t<=hi[j];t++)mask|=1<<((n-7)/2+t);seed[E(i,3)]=mask;}
  }
  ordered++;const result=f({w,seed});if(result.closed){const k=result.root||'search';closed[k]=(closed[k]||0)+1;}else open.push(s);
 }return {n,budget,threeSteps,necklaces,ordered,closed,open};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]),Number(process.argv[3]||1),!process.argv.includes('--only-sides'),process.argv.includes('--paths'))));