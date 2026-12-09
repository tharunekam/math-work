'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs');
function layout(edges){
 const n=10,full=1023,old=edges.map(([a,b])=>(1<<a)|(1<<b)),adj=Array(10).fill(0);for(const [a,b]of edges){adj[a]|=1<<b;adj[b]|=1<<a;}
 const ls=Array.from({length:10},(_,a)=>{const dist=Array.from({length:9},(_,j)=>(a+j+1)%10),d=dist.filter(i=>adj[a]>>i&1);return (1<<((d[0]+9)%10))|(1<<((d[d.length-1]+1)%10));});
 const H=[];for(let a=0;a<10;a++)for(let b=a+1;b<10;b++)if(!(adj[a]>>b&1)&&(ls[a]>>b&1)&&(ls[b]>>a&1))H.push((1<<a)|(1<<b));
 const cuts=edges.map(([a,b])=>{let inside=0,eligible=0;for(let j=a+1;j<b;j++)inside|=1<<j;const forbidden=adj[a]|adj[b]|(1<<a)|(1<<b);eligible=full&~forbidden;return {a,b,inside,eligible};});
 const signed=Array.from({length:32},(_,s)=>s|((31^s)<<5)).filter(s=>!old.some(e=>(s&e)===e));
 const valid=m=>cuts.every(c=>!(m&c.eligible&c.inside)||!(m&c.eligible&~c.inside));
 const patterns=Array.from({length:1024},(_,j)=>j).filter(valid);
 const gaps=Array.from({length:10},(_,i)=>i).filter(i=>cuts.every(({a,b})=>(a<=i&&i<b)!==(a<=((i+5)%10)&&((i+5)%10)<b)));
 const gapMask=Array.from({length:10},(_,g)=>{let v=full;for(const {a,b,inside,eligible} of cuts){const side=a<=g&&g<b;v&=~(eligible&(side?inside:~inside));}return v&full;});
 return {H,signed,patterns,gaps,gapMask};
}
const pop=x=>{let s=0;for(;x;x&=x-1)s++;return s;};
function search(i){
 const edges=graphOrbits(10,8,10)[i],q=layout(edges);if(q.gaps.length)throw Error('outsider forest may have edges');
 const old=q.H,signed=q.signed,pats=q.patterns,table=signed.map(T=>old.map(e=>(e&T)===e?e:0));
 const base=Array.from({length:1<<old.length},(_,H)=>table.map(E=>E.reduce((s,v,j)=>H>>j&1?s|v:s,0)));
 const isolate=pats.map(m=>signed.map((T,j)=>!(T&m)?j:-1).filter(j=>j>=0));
 const counts={partial:0,spokes:0,activeEndpoints:0,perfectMatchings:0},models=[];
 const nums=Array(signed.length).fill(0),I=[];
 function grade(H,M){const adj=Array(16).fill(0),edge=(a,b)=>{adj[a]|=1<<b;adj[b]|=1<<a;};
  for(let k=0;k<old.length;k++)if(H>>k&1){const x=old[k];edge(31-Math.clz32(x&-x),31-Math.clz32(x));}
  I.forEach((m,j)=>{for(let x=m;x;x&=x-1)edge(10+j,31-Math.clz32(x&-x));});
  for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)if(pop(adj[a]&adj[b])>=3)return;
  const cache=new Map([[0,true]]);function match(m){if(cache.has(m))return cache.get(m);const e=m&-m,j=31-Math.clz32(e);for(let x=m&adj[j];x;x&=x-1)if(match(m^e^(x&-x))){cache.set(m,true);return true;}cache.set(m,false);return false;}
  for(const T of signed){const mask=T|64512;let active=0,n=0;for(let j=0;j<16;j++)if((mask>>j&1)&&(adj[j]&mask)){active|=1<<j;n+=pop(adj[j]&mask);}
   if(pop(active)!==8||n>16||!match(active))return;
   for(let a=0;a<16;a++)if(mask>>a&1)for(let b=a+1;b<16;b++)if((mask>>b&1)&&pop(adj[a]&adj[b]&mask)>1)return;
  }counts.perfectMatchings++;if(models.length<10)models.push({H,I:I.slice(),M});
 }
 function visit(lo,M){counts.partial++;const n=I.length;if(nums.some(v=>v>3||n-v>4))return;
  if(n===6){counts.spokes++;for(let H=0;H<base.length;H++)if(signed.every((T,j)=>pop((T&M)|base[H][j])===2+nums[j])){counts.activeEndpoints++;grade(H,M);}return;}
  for(let j=lo;j<pats.length;j++){if(I.some(x=>pop(x&pats[j])>2))continue;I.push(pats[j]);for(const k of isolate[j])nums[k]++;
   visit(j,M|pats[j]);for(const k of isolate[j])nums[k]--;I.pop();}
 }visit(0,0);return {i,edgeRanks:old,transversals:signed.length,possibleMasks:pats.length,counts,models};
}
module.exports={search,layout};
if(require.main===module)console.log(JSON.stringify(search(Number(process.argv[2]))));
