// Research only. node nonparallel-reflections.js translated-phases.json
function search(input) {
 const ps=input.ps.map(BigInt),gs=input.gs.map(z=>z.map(BigInt)),g=input.g.map(BigInt),M=BigInt(input.M),Q=BigInt(input.Q),ids=ps.map((_,i)=>i),P=1417n,L=1921n;
 const N=([x,y])=>x*x+y*y,add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],scale=(s,z)=>z.map(x=>s*x),orb=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]],key=z=>z.join(","),canon=z=>orb(z).find(([x,y])=>x>0n&&y>=0n),mod=(x,m)=>(x%m+m)%m,abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;};
 const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1)),exc=(c,t,s)=>ids.filter(i=>full(c,t,i)&&!full(1-c,s,i)),div=(z,i,cc)=>mul(z,cc?gs[i]:[gs[i][0],-gs[i][1]]).every(x=>x%ps[i]===0n);
 const valid=(z,c,t,E,R)=>N(z)>0n&&N(z)<=R&&mod(z[0]+z[1],2n)===BigInt(c)&&ids.every(i=>div(z,i,false)===full(c,t,i)&&div(z,i,true)===E.includes(i));
 const reflect=(z,v)=>{let d=N(v),[x,y]=mul(mul(v,v),[z[0],-z[1]]);return x%d===0n&&y%d===0n?[x/d,y/d]:null;};
 const rr=input.out[0],R=BigInt(rr.R),count=rr.count,baseline=rr.baseline.map(c=>c.map(a=>a.map(z=>({...z,z:z.z.map(BigInt),r:BigInt(z.r)}))));
 const pts=A=>A.map(c=>c.flatMap((arr,t)=>arr.flatMap(a=>orb(a.z).map(z=>({z,t,E:a.E})))));
 function evaluate(A,verify=false){let B=pts(A),n=B[0].length,pal=new Set(),pair=new Set(),pin=B.map(c=>c.map(()=>new Map())),gg=0n,rad=0n;if(B[1].length!==n||new Set(B.flat().map(a=>key(a.z))).size!==2*n)throw Error("size");for(let c=0;c<2;c++)for(let a of B[c]){if(!valid(a.z,c,a.t,a.E,R))throw Error("invalid");if(N(a.z)>rad)rad=N(a.z);}
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=B[0][i],b=B[1][j],k=N(sub(a.z,b.z));pal.add(k);if(a.t===0&&b.t===0)pair.add(k);if(verify){gg=gcd(gg,k);for(let h of [2*(a.t>>1)+(b.t>>1),4+2*(a.t&1)+(b.t&1)])if(k%ps[h])throw Error("coverage");}for(let [c,h] of [[0,i],[1,j]]){let m=pin[c][h];m.set(k,(m.get(k)||0)+1);}}
 return {K:pal.size,pairK:pair.size,n,rad,gcdK:gg,minPin:Math.min(...pin.flat().map(m=>m.size)),maxFiber:Math.max(...pin.flat().map(m=>Math.max(...m.values()))),deficit:pin.map(c=>c.reduce((a,m)=>a+n-m.size,0))};}
 const rec=(z,c)=>({z:canon(z),E:exc(c,0,0),r:N(z)});
 const baselineStats=evaluate(baseline,true), axes=[[2,5],[1,6],[3,8],[2,7],[4,5],[5,8],[3,10]].map(z=>z.map(BigInt));let best=null,proposals=0,eligible=0,chainCounts={},bestBy=[];
 for(let c of [0,1]){const Pin=c===0?P:L,Tar=c===0?L:P,ec=exc(c,0,0),et=exc(1-c,0,0);for(let v of axes){let d=N(v);if(ids.some(i=>d%ps[i]===0n))continue;let axis0=[1n,0n];for(let offset of [[0,0],[1,0],[0,1],[1,1],[-1,1]].map(z=>z.map(BigInt))){let center=scale(M,offset),toPhysical=w=>mul(g,add(center,w));let pinSets=[axis0,v].map(vv=>{let m=new Map();for(let k=-80;k<=80;k++){if(!k)continue;let z=toPhysical(scale(Pin*BigInt(k),vv));if(valid(z,c,0,ec,R)){let r=rec(z,c);m.set(key(r.z),r);}}return [...m.values()].sort((a,b)=>a.r<b.r?-1:a.r>b.r?1:0);});if(pinSets.some(a=>a.length<8))continue;
 let chains=[];for(let len of [7,5,3]){let pow=d**BigInt(Math.floor(len/2));for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++){if(!x||!y)continue;proposals++;let w=scale(Tar*pow*BigInt(c===0?1:2),[BigInt(x),BigInt(y)]);let zs=[];for(let i=0;i<len;i++){if(!w)break;let z=toPhysical(w);if(!valid(z,1-c,0,et,R))break;zs.push(z);w=reflect(w,i%2===0?axis0:v);}
 if(zs.length!==len)continue;let rs=zs.map(z=>rec(z,1-c));if(new Set(rs.map(r=>key(r.z))).size!==len)continue;eligible++;chainCounts[len]=(chainCounts[len]||0)+1;chains.push({len,zs,rs,rad:rs.reduce((m,a)=>a.r>m?a.r:m,0n)});}}
 chains.sort((a,b)=>b.len-a.len||(a.rad<b.rad?-1:a.rad>b.rad?1:0));if(!chains.length)continue;let local=null;
 for(let split of [4,8,12])for(let seed=0;seed<Math.min(chains.length,12);seed++){let G=[[],[]],seen=[new Set(),new Set()],witness=[];function put(i,r){let k=key(r.z);if(seen[i].has(k)||G[i].length>=count)return false;seen[i].add(k);G[i].push(r);return true;}
 for(let r of pinSets[0].slice(0,split))put(c,r);for(let r of pinSets[1].slice(0,count-split))put(c,r);if(G[c].length!==count)continue;
 for(let j=0;j<chains.length;j++){let a=chains[(j+seed)%chains.length],fresh=a.rs.filter(r=>!seen[1-c].has(key(r.z)));if(fresh.length<2||G[1-c].length+fresh.length>count)continue;for(let r of fresh)put(1-c,r);witness.push(a.zs);if(G[1-c].length===count)break;}
 if(!witness.length)continue;for(let r of baseline[1-c][0])put(1-c,r);if(G[1-c].length!==count)continue;let A=baseline.map((a,i)=>a.map((t,j)=>j===0?G[i]:t));let s=evaluate(A);let result={c,v,center,split,A,stats:s,witness,chainLengths:witness.map(a=>a.length)};if(!local||s.K<local.stats.K)local=result;if(!best||s.K<best.stats.K)best=result;
 }
 if(local)bestBy.push({c,v,center,K:local.stats.K,pairK:local.stats.pairK,chains:local.chainLengths});
 }}
 }
 if(best){best.stats=evaluate(best.A,true);if(best.stats.gcdK!==1n)throw Error("nonprimitive");}
 return {ps,gs,g,M,Q,P,L,R,count,baseline,baselineStats,proposals,eligible,chainCounts,bestBy,best};
}
console.log(JSON.stringify(search(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),(_,v)=>typeof v==='bigint'?v.toString():v,2));
