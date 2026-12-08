// Full-support stable-F25 screens at n=64..69, using the corrected rhombus angle theorem.
import {execFileSync} from "node:child_process";
import {fileURLToPath,pathToFileURL} from "node:url";
const points=Array.from({length:25},(_,i)=>i);
const mod5=x=>(x%5+5)%5;
const h=(a,b)=>mod5((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2);
const pop=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4))&0x0f0f0f0f)*0x01010101>>>24;};
export function maximum(banks,limit) {
 const adj=points.map(i=>points.reduce((mask,j)=>banks.includes(h(i,j))?mask|1<<j:mask,0));
 let largest=0,witness=0;
 for(let mask=1;mask<1<<25;mask+=2){
  const size=pop(mask);if(size<=largest)continue;
  let remaining=mask,okay=true;
  while(remaining&&okay){let frontier=remaining&-remaining,component=frontier;
   while(frontier){
    let near=0;for(let r=frontier;r;r&=r-1)near|=adj[31-Math.clz32(r&-r)];
    frontier=near&remaining&~component;component|=frontier;
    if(pop(component)>limit){okay=false;break;}
   }
   remaining&=~component;
  }
  if(okay){largest=size;witness=mask;}
 }
 return {banks,limit,largest,witness};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
const bounds=[maximum([1],1),maximum([1],3),maximum([1,2],3),maximum([1,4],3),maximum([1,2,3],3)];
if(bounds.map(b=>b.largest).join()!=="7,10,7,7,4")throw Error("component bound");
const program=fileURLToPath(new URL("./inner-diameter-cover.mjs",import.meta.url));
const input=execFileSync(process.execPath,[program,"--profiles","39","44","--g8"],{encoding:"utf8",maxBuffer:16*1024*1024});
const all=[];
for(let n=64;n<=69;n++){
 const counts={n,profiles:0,pentagons:0,rhombus:0,large:0,minimumRhombi:null,maxCross:0};
 for(const row of input.split("\n")) {
  const prefix="profile "+(n-25)+" 25 ";if(!row.startsWith(prefix))continue;
  counts.profiles++;
  const shape=row.slice(prefix.length).split(",").map(Number),d=shape.at(-1);
  if(d>=6){if(n!==69||shape.join()!=="5,6,36")throw Error("unhandled large digit");counts.large++;continue;}
  const E=shape.reduce((a,m)=>a+m*(m-1)/2,0);
  if(E>=2*(n+1)||!shape.includes(4))throw Error("missing two-hue premise");
  if(d===5){counts.pentagons++;continue;}
  const possible=shape.reduce((a,m)=>a+[0,0,1,3,5][m],0);
  const rhombi=shape.filter(m=>m===4).length-(possible-n-1);
  const cross=n*(n-1)/2-E;
  if(rhombi<8||cross>=33*(n+1))throw Error("unexcluded small profile");
  counts.rhombus++;counts.minimumRhombi=Math.min(counts.minimumRhombi??Infinity,rhombi);
  counts.maxCross=Math.max(counts.maxCross,cross);
 }
 all.push(counts);
}
console.log(JSON.stringify({bounds,all},null,2));
}
