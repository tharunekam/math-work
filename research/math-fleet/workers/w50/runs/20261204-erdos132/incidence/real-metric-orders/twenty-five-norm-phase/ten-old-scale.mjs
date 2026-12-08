import {enumerateDoubles} from './eight-double-second-differences.mjs';
import {cyclicScreen} from './shared-cyclic-order.mjs';
import {examineAll} from './rich-small-palettes.mjs';
import {build} from './seventeen-digit-lifts.mjs';
const points=Array.from({length:625},(_,i)=>i);
function solveDoubles(mode,T,axis,scale,sites){
 const g=build(mode),size=sites-T.length, target=size-T.length, B=[0,3,2,2,3];
 const v=(axis%5*scale)%5, w=((axis/5|0)*scale)%5;
 const mate=p=>{const x=p%25,y=p/25|0;return (x+5*v)%25+25*((y+5*w)%25);};
 const digit=p=>p%5+5*((p/25|0)%5);
 const anchors=[0,mate(0),1,mate(1)],imposed=[...new Set([g[0][1],g[mate(0)][1],g[0][mate(1)],g[mate(0)][mate(1)]])];
 if(imposed.length!==3||imposed.some(x=>x%5!==1))throw Error('three anchor codes required');
 const opt=[[],[imposed]];
 for(let h=2;h<=4;h++){const all=[];for(let m=1;m<32;m++){
  const p=[0,1,2,3,4].filter(i=>m&(1<<i)).map(i=>h+5*i);if(p.length===B[h])all.push(p);}
  opt[h]=all;
 }
 const stats={mode,T,axis,scale,menus:0,eligible:0,branches:0,cliqueNodes:0,survive:0,sample:null};
 function extendSingles(Z,need,allow){
  const n=Z.length;if(n<need)return false;
  const bit=Z.map((_,i)=>1n<<BigInt(i)),adj=Z.map(()=>0n),index=new Map(bit.map((b,i)=>[b,i]));
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(allow[g[Z[i]][Z[j]]]){adj[i]|=bit[j];adj[j]|=bit[i];}
  function visit(mask,k){stats.cliqueNodes++;if(!k)return true;let rest=mask,color=0;const ids=[],caps=[];
   while(rest){color++;let independent=rest;while(independent){
    const b=independent&-independent,i=index.get(b);ids.push(i);caps.push(color);rest^=b;independent=(independent^b)&~adj[i];}}
   for(let j=ids.length-1;j>=0;j--){if(caps[j]<k)break;const i=ids[j];mask^=bit[i];if(visit(mask&adj[i],k-1))return true;}return false;}
  return visit((1n<<BigInt(n))-1n,need);
 }
 for(const b of opt[2])for(const c of opt[3])for(const d of opt[4]){
  stats.menus++;const p=[...imposed,...b,...c,...d],allow=Array(25).fill(false);for(const z of p)allow[z]=true;
  const available=points.filter(x=>!T.slice(0,2).includes(digit(x))&&anchors.every(a=>allow[g[a][x]]));
  const single=available.filter(x=>!T.includes(digit(x))),set=new Set(available);
  const pairs=T.slice(2).map(t=>available.filter(x=>digit(x)===t&&set.has(mate(x)))).sort((x,y)=>x.length-y.length);
  if(pairs.some(a=>!a.length)||new Set(single.map(digit)).size<target)continue;stats.eligible++;
  const pins=[];
  function assign(k,Z){stats.branches++;if(k===pairs.length)return extendSingles(Z,target,allow);
   for(const x of pairs[k]){const y=mate(x);if(pins.some(z=>!allow[g[x][z]]||!allow[g[y][z]]))continue;
    const next=Z.filter(z=>allow[g[x][z]]&&allow[g[y][z]]);
    if(next.length<target||new Set(next.map(digit)).size<target)continue;
    pins.push(x,y);if(assign(k+1,next))return true;pins.pop();pins.pop();
   }return false;
  }
  if(assign(0,single)){stats.survive++;if(!stats.sample)stats.sample=p;}
 }
 return stats;
}
const all=cyclicScreen([4,5].map(t=>enumerateDoubles(0,t)));
const menus=examineAll(all,22,10,false,true);
const results=[];
for(const row of menus)for(const {T,A,B} of row.examples){
 if(B.join()!=='0,3,2,2,3'||T.some((v,i)=>v!==i)||!A.every(x=>x===A[0]))throw Error('unexpected digit shape');
 for(const mode of ['ring','tangent'])for(const scale of [1,2]){
  const r=solveDoubles(mode,T,A[0],scale,22);if(r.survive)throw Error('compatible doubles');results.push(r);
 }
}
if(results.length!==24)throw Error('expected six shapes and four local modes');
console.log(JSON.stringify({menus,results},null,2));
