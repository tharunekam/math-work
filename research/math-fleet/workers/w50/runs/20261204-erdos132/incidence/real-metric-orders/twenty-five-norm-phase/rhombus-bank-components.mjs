const V=Array.from({length:25},(_,i)=>i),mod=z=>(z%5+5)%5;
const adj=V.map(a=>V.reduce((z,b)=>mod((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2)===1?z|(1<<b):z,0));
const count=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4))&0x0f0f0f0f)*0x01010101>>>24;};
function cover(mask,graph=adj){let rest=mask,edges=0;while(rest){const lo=rest&-rest;let frontier=lo,comp=lo;while(frontier){
 let unions=0;for(let f=frontier;f;f&=f-1)unions|=graph[31-Math.clz32(f&-f)];
 frontier=unions&rest&~comp;comp|=frontier;if(count(comp)>3)return false;
 }rest^=comp;}return true;}

const h=(a,b)=>mod((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2);
const H=V.map(a=>V.map(b=>h(a,b)));
function solve(n,p,extra){
 let masks=0,placements=0,valid=0,sample;
 const t=n-25,quota=n+1,W=[0,...Array(4).fill(75+6*t)];
 const seed=V.map(()=>0);
 for(let mask=1;mask<1<<25;mask+=2){
  if(count(mask)!==p||!cover(mask))continue;
  masks++;const B=[...W],R=V.filter(i=>mask&(1<<i)),other=V.filter(i=>!(mask&(1<<i)));
  const weighted=R.map(i=>[i,3]);
  for(let i=0;i<p;i++)for(let j=0;j<i;j++)B[H[R[i]][R[j]]]+=9;
  let touched=0;const active=other.map(()=>false);
  function stage(group,start){
   if(group===extra.length){placements++;if(B[1]>=7*quota&&[2,3,4].every(i=>B[i]>=8*quota)){valid++;if(!sample)sample={R,extra:weighted.slice(p).map(a=>[...a]),B:[...B]};}return;}
   const v=extra[group];for(let j=start;j<other.length;j++)if(!active[j]){
    const z=other[j];for(const [i,w] of weighted)B[H[z][i]]+=w*v;
    active[j]=true;weighted.push([z,v]);stage(group+1,extra[group+1]===v?j+1:0);weighted.pop();active[j]=false;
    for(const [i,w] of weighted)B[H[z][i]]-=w*v;
   }
  }
  stage(0,0);
 }
 return {n,p,extra,masks,placements,valid,sample};
}
const doubled=V.map(a=>V.reduce((result,b)=>[1,4].includes(H[a][b])?result|(1<<b):result,0));
function maximum(graph) {
 let largest=0,witness=0;
 for(let mask=1;mask<1<<25;mask+=2) {
  const size=count(mask);
  if(size>largest&&cover(mask,graph)) {largest=size;witness=mask;}
 }
 return {largest,witness};
}
const caps={one:maximum(adj),both:maximum(doubled)};
const last=solve(67,10,[2,2,2,2,2,2]);
if(caps.one.largest!==10||caps.both.largest!==7||last.valid)throw Error("unexpected surviving case");
console.log(JSON.stringify({caps,last},null,2));
