function crossSearch(inputs){
 const N=([x,y])=>x*x+y*y,add=([x,y],[u,v])=>[x+u,y+v],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],key=a=>a.join(","),pos=([x,y])=>x>0n||x===0n&&y>0n,div=([x,y],[u,v])=>(x*u+y*v)%(u*u+v*v)===0n&&(y*u-x*v)%(u*u+v*v)===0n;
 const gauss=p=>{for(let x=1;x*x<p;x++){let y=Math.sqrt(p-x*x);if(Number.isInteger(y))return [BigInt(x),BigInt(y)]}throw Error("split")},gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 let out=[];
 for(const c of inputs){
 let {k,n,scale,ps}=c,A=c.A.map(z=>z.map(BigInt)),cap=BigInt(c.cap),gs=ps.map(gauss),q=BigInt(c.q),frozen=new Set([0,n-1]);
 const mask=i=> (1<<(Math.floor(i/k)))|(1<<(k+i%k)),sig=(i,j)=>mask(i)|mask(j),generic=(i,j)=>Math.floor(i/k)!==Math.floor(j/k)&&i%k!==j%k;
 let pools=A.map((a,i)=>{let h=gs.reduce((a,b,t)=>mask(i)&(1<<t)?a:mul(a,b),[1n,0n]);let p=[],m=Math.floor(Math.sqrt(Number(cap/N(h))))+1;for(let x=-m;x<=m;x++)for(let y=-m;y<=m;y++){let z=mul(h,[BigInt(x),BigInt(y)]);if(pos(z)&&N(z)<=cap&&!div(z,gs[Math.floor(i/k)])&&!div(z,gs[k+i%k]))p.push(z)}p.sort((a,b)=>N(a)<N(b)?-1:N(a)>N(b)?1:key(a).localeCompare(key(b)));let list=p.slice(0,16);if(!list.some(x=>key(x)===key(a)))list.push(a);return list});
 let freq=new Map(),labels=new Map(),pairs=[];
 for(let i=0;i<n;i++)for(let j=i;j<n;j++)pairs.push([i,j]);
 const pid=(i,j)=>i*n+j,lab=(i,j)=>N(add(A[i],A[j]));
 function inc(i,j){let z=lab(i,j),id=pid(i,j);if(!freq.has(z))freq.set(z,new Set());freq.get(z).add(id);labels.set(id,z)}
 function dec(i,j){let id=pid(i,j),z=labels.get(id),s=freq.get(z);if(!s.delete(id))throw Error("bad count");if(!s.size)freq.delete(z);labels.delete(id)}
 for(let [i,j] of pairs)inc(i,j);
 function stats(){let unrelated=0,extra=0,genericUnrelated=0;for(let s of freq.values()){let v=new Set(),w=new Set();for(let id of s){let i=Math.floor(id/n),j=id%n;v.add(sig(i,j));if(generic(i,j))w.add(sig(i,j))}if(v.size>1){unrelated++;extra+=v.size-1}if(w.size>1)genericUnrelated++}return {K:freq.size,unrelated,extra,genericUnrelated}}
 let before=stats(),updates=[],trials=0,matched=0,probes=0,checks=0;
 let selected=pairs.filter(([i,j])=>generic(i,j)&&!frozen.has(i)&&!frozen.has(j));selected.sort((a,b)=>((pid(...a)*2654435761)>>>0)-((pid(...b)*2654435761)>>>0));
 for(let [i,j] of selected){
 const S=sig(i,j),opts=[],old=[A[i],A[j]];
 for(let a of pools[i])for(let b of pools[j]){probes++;let z=N(add(a,b)),s=freq.get(z);if(!s)continue;let witness=null;for(let id of s){let u=Math.floor(id/n),v=id%n;if(u!==i&&u!==j&&v!==i&&v!==j&&generic(u,v)&&sig(u,v)!==S){witness=[u,v];break}}if(witness)opts.push({a,b,z,witness,cost:N(a)+N(b)})}
 if(!opts.length)continue;matched++;
 opts.sort((a,b)=>a.cost<b.cost?-1:a.cost>b.cost?1:0);
 const affected=pairs.filter(([u,v])=>u===i||u===j||v===i||v===j);
 let oldK=freq.size,bestK=oldK,best=null;
 for(let [u,v] of affected)dec(u,v);
 for(let opt of opts.slice(0,16)){trials++;A[i]=opt.a;A[j]=opt.b;for(let [u,v] of affected)inc(u,v);if(freq.size<bestK){bestK=freq.size;best=opt}for(let [u,v] of affected)dec(u,v)}
 A[i]=best?.a||old[0];A[j]=best?.b||old[1];for(let [u,v] of affected)inc(u,v);
 if(best)updates.push({i,j,witness:best.witness,z:String(best.z),before:oldK,after:freq.size});
 }
 let full=new Set(),g=0n,rad=0n;for(let a of A){if(N(a)>rad)rad=N(a);for(let x of A){let z=N(add(a,x));full.add(z);g=gcd(g,z);checks++}}
 if(full.size!==freq.size||rad!==cap||g!==1n||new Set(A.map(key)).size!==n||A.some(a=>!pos(a)))throw Error("audit");
 for(let i=0;i<n;i++)for(let t=0;t<2*k;t++)if(div(A[i],gs[t])===Boolean(mask(i)&(1<<t)))throw Error("type");
 out.push({k,n,scale,ps,q:String(q),cap:String(cap),before,after:stats(),probes,matched,trials,checks,updates,A:A.map(z=>z.map(String))})
 }return out
}
const inputs=require('../lts-w32-20261210t015359z/norm-rectangle.json');
console.log(JSON.stringify(crossSearch(inputs),null,2));
