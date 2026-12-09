// node triangle-star.js ../lts-w32-20261209t184940z/nonparallel-reflections.json
function search(input){
 const ps=input.ps.map(BigInt),gs=input.gs.map(z=>z.map(BigInt)),g=input.g.map(BigInt),R=BigInt(input.R),count=input.count;
 const N=([x,y])=>x*x+y*y,add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],scale=(s,z)=>z.map(x=>s*x),orb=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]],key=z=>z.join(","),canon=z=>orb(z).find(([x,y])=>x>0n&&y>=0n),mod=(x,m)=>(x%m+m)%m,abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;},det=([x,y],[u,v])=>x*v-y*u;
 function inv(a,m){if(m===1n)return 0n;let r=m,s=mod(a,m),x=0n,y=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y];}if(r!==1n)throw Error("inverse");return mod(x,m);}
 const ids=ps.map((_,i)=>i),full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1)),exc=(c,t,s)=>ids.filter(i=>full(c,t,i)&&!full(1-c,s,i)),div=(z,i,cc)=>mul(z,cc?gs[i]:[gs[i][0],-gs[i][1]]).every(x=>x%ps[i]===0n);
 const valid=(z,c,t,E)=>N(z)>0n&&N(z)<=R&&mod(z[0]+z[1],2n)===BigInt(c)&&ids.every(i=>div(z,i,false)===full(c,t,i)&&div(z,i,true)===E.includes(i));
 const baseline=input.baseline.map(c=>c.map(t=>t.map(a=>({...a,z:a.z.map(BigInt),r:BigInt(a.r)}))));
 const rec=(z,c)=>({z:canon(z),E:exc(c,0,0),r:N(z)});
 function fill(records,old){let m=new Map();for(let a of [...records,...old])if(m.size<count)m.set(key(a.z),a);return [...m.values()];}
 function evalAll(A,check=false){let B=A.map(c=>c.flatMap((arr,t)=>arr.flatMap(a=>orb(a.z).map(z=>({z,t,E:a.E}))))),n=B[0].length,pal=new Set(),pair=new Set(),gg=0n,rad=0n,counts=[0,0],maxFiber=0,minPin=n,rows=B.map(c=>c.map(()=>new Map()));if(n!==B[1].length||new Set(B.flat().map(a=>key(a.z))).size!==2*n)throw Error("card");for(let c=0;c<2;c++)for(let a of B[c]){if(check&&!valid(a.z,c,a.t,a.E))throw Error("valid");if(N(a.z)>rad)rad=N(a.z);}
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=B[0][i],b=B[1][j],k=N(sub(a.z,b.z));pal.add(k);if(a.t===0&&b.t===0)pair.add(k);if(check){gg=gcd(gg,k);for(let h of [2*(a.t>>1)+(b.t>>1),4+2*(a.t&1)+(b.t&1)])if(k%ps[h])throw Error("coverage");}for(let [c,h] of [[0,i],[1,j]]){let m=rows[c][h];m.set(k,(m.get(k)||0)+1);}}
 for(let c=0;c<2;c++)for(let row of rows[c]){minPin=Math.min(minPin,row.size);for(let m of row.values()){maxFiber=Math.max(maxFiber,m);if(m>=3)counts[c]++;}}
 return {n,K:pal.size,pairK:pair.size,rad,gcdK:gg,maxFiber,minPin,tripleCounts:counts};}
 const baselineStats=evalAll(baseline,true);let results=[],stats=[];
 for(let c=0;c<2;c++){let P=BigInt(c?input.L:input.P),L=BigInt(c?input.P:input.L),ec=exc(c,0,0),et=exc(1-c,0,0);
 let dirs=[];for(let k of [5,10])for(let x=1;x<=160;x++)for(let y=-160;y<=160;y++){let d1=[BigInt(x),BigInt(y)];if(gcd(...d1)!==1n)continue;for(let u=-160;u<=160;u++){let vv=BigInt(k)*L+d1[1]*BigInt(u);if(vv%d1[0])continue;let v=vv/d1[0];if(abs(v)>160n)continue;let d2=[BigInt(u),v],d3=sub(d2,d1);if(gcd(...d2)!==1n||gcd(...d3)!==1n)continue;let ds=[d1,d2,d3],qs=ds.map(d=>N(d)/gcd(N(d),2n));if(qs.some(q=>gcd(q,P*L)!==1n||q%5n!==0n)||det(d1,d2)%5n||det(d1,d3)%5n)continue;if(gcd(qs[0],qs[1])===1n&&gcd(qs[0],qs[2])===1n&&gcd(qs[1],qs[2])===1n)continue;let Q=qs.reduce((a,b)=>a*b/gcd(a,b),1n);dirs.push({ds,qs,Q});}}
 dirs.sort((a,b)=>a.Q<b.Q?-1:a.Q>b.Q?1:0);
 let tested=0,triangles=0,anchorsTested=0,compatible=0,clusters=0,shortlist=[];
 for(let {ds,qs,Q} of dirs.slice(0,250)){let [d1,d2,d3]=ds;
 for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++){tested++;let w=add(scale(BigInt(a),d1),scale(BigInt(b),d2)),us=[w,add(w,scale(2n,d1)),add(w,scale(2n,d2))],pins=us.map(u=>mul(g,scale(P,u)));if(pins.some(z=>!valid(z,c,0,ec))||new Set(pins.map(z=>key(canon(z)))).size!==3)continue;triangles++;
 let starts=[us[0],us[0],us[1]],cs=ds.map((d,i)=>{let z=det(d,starts[i]);if(z%L)throw Error("det");return P*z/L;});
 let ss=ds.map((d,i)=>mod(d[1]*inv(d[0],qs[i]),qs[i])),ii=ds.map((d,i)=>mod(cs[i]*inv(d[0],qs[i]),qs[i]));
 let pool=[];for(let x=-1600;x<=1600;x++){let xx=BigInt(x),yy=0n,m=1n,ok=true;anchorsTested++;for(let i=0;i<3;i++){let q=qs[i],z=mod(ss[i]*xx+ii[i],q),d=gcd(m,q);if((z-yy)%d){ok=false;break;}let f=q/d;yy+=m*mod((z-yy)/d*inv(m/d,f),f);m*=f;}if(!ok)continue;compatible++;yy=mod(yy,Q);if(yy>Q/2n)yy-=Q;let v=[xx,yy];
 let vs=[v];for(let i=0;i<3;i++){let d=ds[i],num=2n*(cs[i]-det(d,v)),q=N(d);if(num%q)throw Error("reflection CRT");vs.push(add(v,scale(num/q,[-d[1],d[0]])));}let zs=vs.map(z=>mul(g,scale(L,z)));if(zs.some(z=>!valid(z,1-c,0,et))||new Set(zs.map(z=>key(canon(z)))).size!==4)continue;
 for(let i=0;i<3;i++){let sides=i===0?[1,2]:i===1?[1,3]:[2,3];let label=N(sub(pins[i],zs[0]));if(sides.some(k=>N(sub(pins[i],zs[k]))!==label))throw Error("fiber");}
 clusters++;pool.push({zs,rad:zs.reduce((m,z)=>N(z)>m?N(z):m,0n)});
 }if(!pool.length)continue;pool.sort((a,b)=>a.rad<b.rad?-1:a.rad>b.rad?1:0);let rs=[],seen=new Set(),witness=[];for(let item of pool){let rr=item.zs.map(z=>rec(z,1-c));if(rr.some(z=>seen.has(key(z.z)))||rs.length+4>count)continue;for(let r of rr){rs.push(r);seen.add(key(r.z));}witness.push(item.zs);}
 let score=witness.length*1000000-Number(pool[0].rad)/Number(R);shortlist.push({c,pins,witness,ds,qs,Q,us,cs,rs,score});if(shortlist.length>50){shortlist.sort((a,b)=>b.score-a.score);shortlist.length=25;}
 if(triangles>=120)break;
 }if(triangles>=120)break;}
 shortlist.sort((a,b)=>b.score-a.score);let best=null;for(let item of shortlist.slice(0,12)){let A=baseline.map((a,i)=>a.map((t,j)=>j!==0?t:i===c?fill(item.pins.map(z=>rec(z,c)),t):fill(item.rs,t)));let s=evalAll(A);if(!best||s.K<best.stats.K)best={...item,A,stats:s};}if(best){best.stats=evalAll(best.A,true);results.push(best);}stats.push({c,directions:dirs.length,tested,triangles,anchorsTested,compatible,clusters,shortlist:shortlist.length});
 }
 return {ps,gs,g,R,Q:input.Q,P:input.P,L:input.L,count,baseline,baselineStats,stats,results};
}
console.log(JSON.stringify(search(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),(_,v)=>typeof v==='bigint'?v.toString():v,2));
