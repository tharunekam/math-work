// node sparse-reflection.js path/to/same-sign-search.json
function sparse(input){
 const ps=input.ps.map(BigInt),gs=input.gs.map(z=>z.map(BigInt)),g=input.g.map(BigInt),R=BigInt(input.R),count=input.count;
 const N=([x,y])=>x*x+y*y,add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],scale=(s,z)=>z.map(x=>s*x),orb=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]],key=z=>z.join(","),canon=z=>orb(z).find(([x,y])=>x>0n&&y>=0n),mod=(x,m)=>(x%m+m)%m,abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;},det=([x,y],[u,v])=>x*v-y*u;
 function inv(a,m){if(m===1n)return 0n;let r=m,s=mod(a,m),x=0n,y=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y];}if(r!==1n)throw Error("inverse");return mod(x,m);}
 const ids=ps.map((_,i)=>i),full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1)),exc=(c,t,s)=>ids.filter(i=>full(c,t,i)&&!full(1-c,s,i)),div=(z,i,cc)=>mul(z,cc?gs[i]:[gs[i][0],-gs[i][1]]).every(x=>x%ps[i]===0n);
 const valid=(z,c,t,E)=>N(z)>0n&&N(z)<=R&&mod(z[0]+z[1],2n)===BigInt(c)&&ids.every(i=>div(z,i,false)===full(c,t,i)&&div(z,i,true)===E.includes(i));
 const baseline=input.baseline.map(c=>c.map(t=>t.map(a=>({...a,z:a.z.map(BigInt),r:BigInt(a.r)}))));
 const rec=(z,c)=>({z:canon(z),E:exc(c,0,0),r:N(z)});
 function fill(records,old){let m=new Map();for(let a of [...records,...old])if(m.size<count&&!m.has(key(a.z)))m.set(key(a.z),a);return [...m.values()];}
 function evaluate(A){let B=A.map(c=>c.flatMap((arr,t)=>arr.flatMap(a=>orb(a.z).map(z=>({z,t,E:a.E}))))),n=B[0].length,pal=new Set(),pair=new Set(),gg=0n,rad=0n,rows=B.map(c=>c.map(()=>new Map()));if(n!==B[1].length||new Set(B.flat().map(a=>key(a.z))).size!==2*n)throw Error("card");for(let c=0;c<2;c++)for(let a of B[c]){if(!valid(a.z,c,a.t,a.E))throw Error("valid");if(N(a.z)>rad)rad=N(a.z);}
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=B[0][i],b=B[1][j],k=N(sub(a.z,b.z));pal.add(k);if(a.t===0&&b.t===0)pair.add(k);gg=gcd(gg,k);for(let h of [2*(a.t>>1)+(b.t>>1),4+2*(a.t&1)+(b.t&1)])if(k%ps[h])throw Error("coverage");for(let [c,h] of [[0,i],[1,j]]){let m=rows[c][h];m.set(k,(m.get(k)||0)+1);}}
 let maxFiber=0,tripleCounts=[0,0];for(let c=0;c<2;c++)for(let row of rows[c])for(let v of row.values()){maxFiber=Math.max(maxFiber,v);if(v>=3)tripleCounts[c]++;}
 return {n,K:pal.size,pairK:pair.size,rad,gcdK:gg,maxFiber,tripleCounts};}
 let result=[], stats=[];
 for(const item of input.results){let c=item.c,L=BigInt(c?input.P:input.L),et=exc(1-c,0,0),ds=item.ds.map(z=>z.map(BigInt)),qs=item.qs.map(BigInt),cs=item.cs.map(BigInt),pins=item.pins.map(z=>z.map(BigInt));
 let groups=[],seen=new Set(),attempts=0,validClusters=0,pairCounts=[0,0,0];
 for(let h=0;h<3;h++){let i=h,j=(h+1)%3,q=qs[i],r=qs[j],d=gcd(q,r),m=q*r/d;
 let si=mod(ds[i][1]*inv(ds[i][0],q),q),sj=mod(ds[j][1]*inv(ds[j][0],r),r),ti=mod(cs[i]*inv(ds[i][0],q),q),tj=mod(cs[j]*inv(ds[j][0],r),r);
 for(let x=-2400;x<=2400;x++){let xx=BigInt(x),y0=mod(si*xx+ti,q),y1=mod(sj*xx+tj,r);attempts++;if((y1-y0)%d)continue;let yy=mod(y0+q*mod((y1-y0)/d*inv(q/d,r/d),r/d),m);if(yy>m/2n)yy-=m;
 for(let shift=-1;shift<=1;shift++){let v=[xx,yy+BigInt(shift)*m],vs=[v];for(let k of [i,j]){let num=2n*(cs[k]-det(ds[k],v)),den=N(ds[k]);if(num%den)throw Error("CRT");vs.push(add(v,scale(num/den,[-ds[k][1],ds[k][0]])));}
 let zs=vs.map(z=>mul(g,scale(L,z)));if(zs.some(z=>!valid(z,1-c,0,et))||new Set(zs.map(z=>key(canon(z)))).size!==3)continue;let common=[0,1,2].find(p=>zs.every(z=>N(sub(pins[p],z))===N(sub(pins[p],zs[0]))));if(common===undefined)throw Error("fiber");
 let rs=zs.map(z=>rec(z,1-c)),sig=rs.map(a=>key(a.z)).sort().join(";");if(seen.has(sig))continue;seen.add(sig);validClusters++;pairCounts[h]++;groups.push({rs,zs,common,h,rad:zs.reduce((a,z)=>N(z)>a?N(z):a,0n)});
 }}
 }
 groups.sort((a,b)=>a.rad<b.rad?-1:a.rad>b.rad?1:0);
 let pool=[0,1,2].flatMap(h=>groups.filter(x=>x.h===h).slice(0,100)); 
 const A=baseline.map((a,i)=>a.map((t,j)=>i===c&&j===0?fill(pins.map(z=>rec(z,c)),t):t.slice()));
 const sources=A[c].flat().map(a=>a.z), fixed=new Set(), cache=new Map();
 function labels(a){let k=key(a.z);if(!cache.has(k)){let s=new Set();for(let z of sources)for(let w of orb(a.z))s.add(N(sub(z,w)));cache.set(k,s);}return cache.get(k);}
 for(let a of A[1-c].slice(1).flat())for(let k of labels(a))fixed.add(k);
 for(let group of pool){group.labels=new Set(group.rs.flatMap(a=>[...labels(a)]));}
 for(let a of baseline[1-c][0])labels(a);
 let variants=[];
 for(let quota of [0,1,2,3,4,5]){let pal=new Set(fixed),chosen=[],records=[],used=new Set();
 function addRecords(rs){for(let a of rs){let k=key(a.z);if(used.has(k))continue;used.add(k);records.push(a);for(let v of labels(a))pal.add(v);}}
 for(let t=0;t<quota;t++){let best=null,score=Infinity;for(let group of pool){if(group.rs.some(a=>used.has(key(a.z))))continue;let cost=0;for(let v of group.labels)if(!pal.has(v))cost++;if(cost<score){score=cost;best=group;}}if(!best)break;chosen.push({zs:best.zs,common:best.common,h:best.h});addRecords(best.rs);}
 while(records.length<count){let best=null,score=Infinity;for(let a of baseline[1-c][0]){if(used.has(key(a.z)))continue;let cost=0;for(let v of labels(a))if(!pal.has(v))cost++;if(cost<score){score=cost;best=a;}}if(!best)throw Error("fill");addRecords([best]);}
 let B=A.map((a,i)=>a.map((t,j)=>i===1-c&&j===0?records:t));let s=evaluate(B);if(s.K!==pal.size)throw Error("palette mismatch");variants.push({quota,chosen,A:B,stats:s});}
 stats.push({c,attempts,validClusters,pairCounts,pool:pool.length,variants:variants.map(x=>({quota:x.quota,actual:x.chosen.length,stats:x.stats}))});let best=variants.filter(x=>x.chosen.length>0).sort((a,b)=>a.stats.K-b.stats.K)[0];if(best)result.push({c,pins,ds,qs,cs,...best});result.push({c,pins,ds,qs,cs,...variants[0]});
 }
 return {ps,gs,g,R,P:input.P,L:input.L,Q:input.Q,count,baseline,baselineStats:evaluate(baseline),stats,result};
}
console.log(JSON.stringify(sparse(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),(_,v)=>typeof v==='bigint'?v.toString():v,2));
