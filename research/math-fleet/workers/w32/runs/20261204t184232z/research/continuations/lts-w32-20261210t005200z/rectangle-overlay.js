function search(input){
const N=([x,y])=>x*x+y*y,add=([x,y],[u,v])=>[x+u,y+v],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],key=a=>a.join(","),pos=([x,y])=>x>0n||x===0n&&y>0n,div=([x,y],[u,v])=>(x*u+y*v)%(u*u+v*v)===0n&&(y*u-x*v)%(u*u+v*v)===0n;
const gauss=p=>{for(let x=1;x*x<p;x++){let y=Math.sqrt(p-x*x);if(Number.isInteger(y))return [BigInt(x),BigInt(y)]}throw Error("split")};
const normCompare=(a,b)=>N(a)<N(b)?-1:N(a)>N(b)?1:key(a).localeCompare(key(b));
let out=[];
for(let c of input.filter(c=>c.k>=8)){
let {k,scale,ps}=c,n=k*k,q=BigInt(c.q),cap=BigInt(c.best.radius),A=c.A.map(a=>a.map(BigInt)),gs=ps.map(gauss),frozen=new Set([0,n-1]);
let pools=A.map((a,i)=>{let h=gs.reduce((a,b,t)=>t===Math.floor(i/k)||t===k+i%k?a:mul(a,b),[1n,0n]);let p=[],m=Math.floor(Math.sqrt(Number(cap/N(h))));for(let x=-m;x<=m;x++)for(let y=-m;y<=m;y++){let z=mul(h,[BigInt(x),BigInt(y)]);if(pos(z)&&N(z)<=cap&&!div(z,gs[Math.floor(i/k)])&&!div(z,gs[k+i%k]))p.push(z)}return p.sort(normCompare)});
let freq=new Map();function inc(z,v){let count=(freq.get(z)||0)+v;if(count===0)freq.delete(z);else freq.set(z,count)}for(let i=0;i<n;i++)for(let j=i;j<n;j++)inc(N(add(A[i],A[j])),1);
function incident(ids){let all=[];let set=new Set(ids);for(let i of ids)for(let j=0;j<n;j++)if(!set.has(j)||i<=j)all.push([i,j]);return all}
let considered=0,viable=0,matched=0,checked=0,updates=[],forced=[];
for(let i=0;i<k;i++)for(let u=i+1;u<k;u++)for(let j=0;j<k;j++)for(let v=j+1;v<k;v++){
let ids=[i*k+j,i*k+v,u*k+j,u*k+v];if(ids.some(x=>frozen.has(x)))continue;considered++;
if(q/(BigInt(ps[i])*BigInt(ps[u]))+q/(BigInt(ps[k+j])*BigInt(ps[k+v]))>4n*cap)continue;viable++;
// Enumerate the two diagonal vector sum sets. Keep all candidates for the first diagonal up to the first 48 shortest points in each type.
let maps=new Map();
for(let a of pools[ids[0]].slice(0,48))for(let d of pools[ids[3]].slice(0,48)){let s=key(add(a,d));if(!maps.has(s))maps.set(s,[a,d])}
let opts=[];
for(let b of pools[ids[1]].slice(0,48))for(let c of pools[ids[2]].slice(0,48)){let w=maps.get(key(add(b,c)));if(w){let points=[w[0],b,c,w[1]],cost=points.reduce((a,x)=>a+N(x),0n);opts.push({points,cost})}}
if(!opts.length)continue;matched++;
opts.sort((a,b)=>a.cost<b.cost?-1:a.cost>b.cost?1:0);
let pairs=incident(ids),old=ids.map(x=>A[x]),before=freq.size,bestK=before,best=null;
for(let [x,y] of pairs)inc(N(add(A[x],A[y])),-1);
for(let {points} of opts.slice(0,12)){checked++;ids.forEach((x,j)=>A[x]=points[j]);for(let [x,y] of pairs)inc(N(add(A[x],A[y])),1);if(freq.size<bestK){bestK=freq.size;best=points}for(let [x,y] of pairs)inc(N(add(A[x],A[y])),-1)}
if(!best&&forced.length===0)forced.push({ids,points:opts[0].points.map(a=>a.map(String))});
ids.forEach((x,j)=>A[x]=(best||old)[j]);for(let [x,y] of pairs)inc(N(add(A[x],A[y])),1);if(best){updates.push({ids,before,after:freq.size});}
}
let rect=0,cleanRect=0;for(let i=0;i<k;i++)for(let u=i+1;u<k;u++)for(let j=0;j<k;j++)for(let v=j+1;v<k;v++){
let a=add(A[i*k+j],A[u*k+v]),b=add(A[i*k+v],A[u*k+j]);if(key(a)===key(b)){rect++;if(ps.every((p,t)=>(N(a)%BigInt(p)!==0n)===[i,u,k+j,k+v].includes(t)))cleanRect++}}
out.push({k,scale,n,cap:String(cap),considered,viable,matched,checked,updates,forced,base:c.best.K,K:freq.size,rect,cleanRect,A:A.map(a=>a.map(String))})
}
return out
}
console.log(JSON.stringify(search(require('./equal-radius-search.json')),null,2));
