// node replay.js sparse-reflection.json
function replay(o){
 const norm=(x,y)=>x*x+y*y,dist=(a,b)=>norm(a[0]-b[0],a[1]-b[1]),rot=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]],gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a},ps=o.ps.map(BigInt),gs=o.gs.map(z=>z.map(BigInt)),radius=BigInt(o.R);
 let checks=0,witnesses=0,rows=[];
 for(let item of [{A:o.baseline,stats:o.baselineStats,chosen:[]},...o.result]){
 let C=item.A.map(c=>c.flatMap((t,k)=>t.flatMap(a=>rot(a.z.map(BigInt)).map(z=>({z,k,E:a.E}))))),D=[],pair=[],max=0,trip=[0,0],rad=0n,gg=0n;
 if(C[0].length!==256||C[1].length!==256||new Set(C.flat().map(a=>a.z.join(","))).size!==512)throw Error("size");
 for(let c=0;c<2;c++)for(let a of C[c]){let [x,y]=a.z,r=norm(x,y);if(r>radius||r===0n||((x+y)%2n+2n)%2n!==BigInt(c))throw Error("radius/parity");if(r>rad)rad=r;
 for(let i=0;i<8;i++){let [u,v]=gs[i],want=c===0?(i<4?(i>>1)===(a.k>>1):((i-4)>>1)===(a.k&1)):(i<4?(i&1)===(a.k>>1):(i&1)===(a.k&1));if(((x*u+y*v)%ps[i]===0n&&(y*u-x*v)%ps[i]===0n)!==want)throw Error("prime");if(((x*u-y*v)%ps[i]===0n&&(y*u+x*v)%ps[i]===0n)!==a.E.includes(i))throw Error("erasure");}}
 let mat=C[0].map(a=>C[1].map(b=>{let d=dist(a.z,b.z);if(d%ps[2*(a.k>>1)+(b.k>>1)]||d%ps[4+2*(a.k&1)+(b.k&1)])throw Error("coverage");return d;}));
 for(let i=0;i<256;i++)for(let j=0;j<256;j++){let v=mat[i][j];D.push(v);gg=gcd(gg,v);if(C[0][i].k===0&&C[1][j].k===0)pair.push(v);checks++;}
 const sortedCount=a=>{a.sort((a,b)=>a<b?-1:a>b?1:0);return a.reduce((n,v,i)=>n+(i===0||v!==a[i-1]?1:0),0);};
 for(let c=0;c<2;c++)for(let i=0;i<256;i++){let v=c===0?mat[i].slice():mat.map(a=>a[i]);v.sort((a,b)=>a<b?-1:a>b?1:0);for(let j=0;j<256;){let k=j+1;while(k<256&&v[k]===v[j])k++;max=Math.max(max,k-j);if(k-j>=3)trip[c]++;j=k;}}
 let K=sortedCount(D),pairK=sortedCount(pair);if(K!==item.stats.K||pairK!==item.stats.pairK||gg.toString()!==item.stats.gcdK||rad.toString()!==item.stats.rad||max!==item.stats.maxFiber||trip.join()!==item.stats.tripleCounts.join())throw Error("receipt");
 for(let w of item.chosen){let p=item.pins[w.common].map(BigInt),zs=w.zs.map(z=>z.map(BigInt));if(!C[item.c].some(a=>a.z.join()===p.join())||zs.some(z=>!C[1-item.c].some(a=>a.z.join()===z.join()))||zs.some(z=>dist(p,z)!==dist(p,zs[0])))throw Error("witness");witnesses++;}
 rows.push({K,pairK,max,trip,rad:String(rad),gcd:String(gg)});
 }
 return {checks,witnesses,rows};
}
console.log(JSON.stringify(replay(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
