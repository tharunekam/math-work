// Independent physical-subspace enumeration. Pair histogram bins: illegal intersections, >4 forced shorts, cap failure, passes necessary tests.
console.log(JSON.stringify((function physical(){
 const F=[0,1,2],T=[[0,1],[1,0],[1,1],[1,2]],V=F.flatMap(a=>F.flatMap(b=>F.flatMap(c=>F.map(d=>[a,b,c,d]))));
 const mod=x=>(x%3+3)%3,enc=x=>x.reduce((a,b)=>a*3+b,0),add=(x,y)=>enc(V[x].map((v,i)=>mod(v+V[y][i]))),neg=x=>enc(V[x].map(v=>mod(-v))),canon=x=>Math.min(x,neg(x));
 const assert=(p,m)=>{if(!p)throw Error(m)},key=a=>[...a].sort((a,b)=>a-b).join(",");
 const dirs=V.map((_,x)=>x).filter(x=>x&&canon(x)===x),A=new Set(dirs.filter(x=>x%9===0)),kernels=new Map;
 for(let i=0;i<dirs.length;i++)for(let j=i+1;j<dirs.length;j++){let x=dirs[i],y=dirs[j],w=new Set([0,x,neg(x),y,neg(y),add(x,y),add(x,neg(y)),add(neg(x),y),add(neg(x),neg(y))]);assert(w.size===9,"span");kernels.set(key(w),w);}
 assert(kernels.size===130,"kernel count");
 const report=[];
 for(const Q0 of [[],[9],[9,27]])for(const t of T){
 const Q=new Set(Q0),hosts=[],lookup=new Map;
 for(const w of kernels.values()){let kd=[...w].filter(x=>x&&canon(x)===x),ka=kd.filter(x=>A.has(x));if(ka.length>1||ka.some(x=>!Q.has(x)))continue;
 const used=new Set;for(let x=0;x<81;x++)if(!used.has(x)){const pts=new Set([...w].map(y=>add(x,y)));for(const y of pts)used.add(y);const h={kd,ka,pts};lookup.set(key(pts),hosts.length);hosts.push(h);}}
 function gp(x){const [a,b,c,d]=V[x];return enc([mod(a+c),mod(b+d),mod(c+t[0]),mod(d+t[1])]);}
 const next=hosts.map(h=>lookup.get(key([...h.pts].map(gp))));assert(next.every(x=>x!==undefined),"g closure");
 function check(ids){const S=new Set;for(let i=0;i<ids.length;i++)for(let j=i+1;j<ids.length;j++){const a=hosts[ids[i]],b=hosts[ids[j]],k=a.kd.filter(x=>b.kd.includes(x)),p=[...a.pts].filter(x=>b.pts.has(x));if(k.length>1||k.some(x=>!Q.has(x))||(k.length&&p.length))return 0;if(!k.length){assert(p.length===1,"transverse affine planes");S.add(p[0]);}}
 for(const i of ids){const h=hosts[i];if(h.ka.length+[...S].filter(x=>h.pts.has(x)).length>4)return 1;}
 const ps=[...S];for(let i=0;i<ps.length;i++)for(let j=i+1;j<ps.length;j++){if(S.has(neg(add(ps[i],ps[j])))||Q.has(canon(add(ps[i],neg(ps[j])))))return 2;}return 3;}
 const seen=new Set,orbits=[];for(let x=0;x<hosts.length;x++)if(!seen.has(x)){const ids=[...new Set([x,next[x],next[next[x]]])];assert(ids.length===1||ids.length===3,"orbit length");for(const i of ids)seen.add(i);if(check(ids)===3)orbits.push({ids,ty:ids.length===1?"F":hosts[x].ka.length?"S":"G"});}
 let byType={},pairs={};for(const o of orbits)byType[o.ty]=(byType[o.ty]||0)+1;
 for(let i=0;i<orbits.length;i++)for(let j=i+1;j<orbits.length;j++){const a=orbits[i],b=orbits[j],k=[a.ty,b.ty].sort().join("");pairs[k]??=[0,0,0,0];pairs[k][check(a.ids.concat(b.ids))]++;}
 assert(byType.G===243,"graph orbit count");assert(pairs.GG.join()==="22842,2187,4374,0","independent graph-pair replay");
 if(pairs.GS)assert(pairs.GS.slice(1).every(x=>x===0),"mixed kernel collision");
 report.push({Q:Q0,t,byType,pairs});
 }
 return report;
})()));
