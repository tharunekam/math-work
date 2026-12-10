function normSearch(base,overlays){
 const N=([x,y])=>x*x+y*y,add=([x,y],[u,v])=>[x+u,y+v],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],key=a=>a.join(","),pos=([x,y])=>x>0n||x===0n&&y>0n,div=([x,y],[u,v])=>(x*u+y*v)%(u*u+v*v)===0n&&(y*u-x*v)%(u*u+v*v)===0n;
 const gauss=p=>{for(let x=1;x*x<p;x++){let y=Math.sqrt(p-x*x);if(Number.isInteger(y))return [BigInt(x),BigInt(y)]}throw Error("split")};
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 let out=[];
 for(let c of base){
 let {k,scale,ps}=c,n=k*k,q=BigInt(c.q),cap=BigInt(c.best.radius),prev=overlays.find(o=>o.k===k&&o.scale===scale),A=(prev?.A||c.A).map(a=>a.map(BigInt)),gs=ps.map(gauss),frozen=new Set([0,n-1]);
 let pools=A.map((a,i)=>{let h=gs.reduce((a,b,t)=>t===Math.floor(i/k)||t===k+i%k?a:mul(a,b),[1n,0n]);let p=[],m=Math.floor(Math.sqrt(Number(cap/N(h))))+1;for(let x=-m;x<=m;x++)for(let y=-m;y<=m;y++){let z=mul(h,[BigInt(x),BigInt(y)]);if(pos(z)&&N(z)<=cap&&!div(z,gs[Math.floor(i/k)])&&!div(z,gs[k+i%k]))p.push(z)}p.sort((a,b)=>N(a)<N(b)?-1:N(a)>N(b)?1:key(a).localeCompare(key(b)));let list=p.slice(0,40);if(!list.some(x=>key(x)===key(a)))list.push(a);return list});
 let freq=new Map();function inc(z,v){let count=(freq.get(z)||0)+v;if(count===0)freq.delete(z);else if(count<0)throw Error("negative frequency");else freq.set(z,count)}
 for(let i=0;i<n;i++)for(let j=i;j<n;j++)inc(N(add(A[i],A[j])),1);
 let start=freq.size,considered=0,matched=0,tested=0,updates=[],belowVector=0,belowVectorMatched=0;
 for(let i=0;i<k;i++)for(let u=i+1;u<k;u++)for(let j=0;j<k;j++)for(let v=j+1;v<k;v++){
 let ids=[i*k+j,i*k+v,u*k+j,u*k+v];if(ids.some(x=>frozen.has(x)))continue;considered++;
 let impossibleVector=q/(BigInt(ps[i])*BigInt(ps[u]))+q/(BigInt(ps[k+j])*BigInt(ps[k+v]))>4n*cap;
 if(impossibleVector)belowVector++;
 let maps=new Map();
 for(let a of pools[ids[0]])for(let d of pools[ids[3]]){let s=add(a,d),z=N(s),entry={a,d,s,cost:N(a)+N(d)};let list=maps.get(z)||[];if(list.length<3){list.push(entry);maps.set(z,list)}}
 let opts=[];
 for(let b of pools[ids[1]])for(let c of pools[ids[2]]){let t=add(b,c),z=N(t);for(let w of maps.get(z)||[]){if(key(w.s)===key(t))continue;opts.push({points:[w.a,b,c,w.d],cost:w.cost+N(b)+N(c),z})}}
 if(!opts.length)continue;matched++;if(impossibleVector)belowVectorMatched++;
 opts.sort((a,b)=>a.cost<b.cost?-1:a.cost>b.cost?1:0);
 let pairs=[],set=new Set(ids);for(let x of ids)for(let y=0;y<n;y++)if(!set.has(y)||x<=y)pairs.push([x,y]);
 let old=ids.map(x=>A[x]),before=freq.size,bestK=before,best=null;
 for(let [x,y] of pairs)inc(N(add(A[x],A[y])),-1);
 for(let opt of opts.slice(0,24)){tested++;ids.forEach((x,j)=>A[x]=opt.points[j]);for(let [x,y] of pairs)inc(N(add(A[x],A[y])),1);if(freq.size<bestK){bestK=freq.size;best=opt.points}for(let [x,y] of pairs)inc(N(add(A[x],A[y])),-1)}
 ids.forEach((x,j)=>A[x]=(best||old)[j]);for(let [x,y] of pairs)inc(N(add(A[x],A[y])),1);if(best)updates.push({ids,before,after:freq.size,impossibleVector});
 }
 let normOnly=0,normOnlyClean=0,vector=0,belowVectorActual=0,examples=[];
 for(let i=0;i<k;i++)for(let u=i+1;u<k;u++)for(let j=0;j<k;j++)for(let v=j+1;v<k;v++){let ids=[i*k+j,i*k+v,u*k+j,u*k+v],s=add(A[ids[0]],A[ids[3]]),t=add(A[ids[1]],A[ids[2]]);if(N(s)!==N(t))continue;if(key(s)===key(t)){vector++;continue}normOnly++;let clean=ps.every((p,t)=>(N(s)%BigInt(p)!==0n)===[i,u,k+j,k+v].includes(t));if(clean)normOnlyClean++;let impossibleVector=q/(BigInt(ps[i])*BigInt(ps[u]))+q/(BigInt(ps[k+j])*BigInt(ps[k+v]))>4n*cap;if(impossibleVector)belowVectorActual++;if(examples.length<10)examples.push({ids,s:s.map(String),t:t.map(String),label:String(N(s)),clean,impossibleVector})}
 let D=new Set(),g=0n,rad=0n;
 for(let a of A){if(N(a)>rad)rad=N(a);for(let x of A){let z=N(add(a,x));D.add(z);g=gcd(g,z)}}
 if(D.size!==freq.size||rad!==cap||g!==1n||new Set(A.map(key)).size!==n||A.some(a=>!pos(a)))throw Error("audit");
 out.push({k,scale,n,ps,q:String(q),cap:String(cap),start,K:D.size,considered,matched,tested,belowVector,belowVectorMatched,belowVectorActual,normOnly,normOnlyClean,vector,updates,examples,A:A.map(a=>a.map(String))});
 }
 return out
}
const base=require('../lts-w32-20261210t005200z/equal-radius-search.json');
const overlays=require('../lts-w32-20261210t005200z/rectangle-overlay.json');
console.log(JSON.stringify(normSearch(base,overlays),null,2));
