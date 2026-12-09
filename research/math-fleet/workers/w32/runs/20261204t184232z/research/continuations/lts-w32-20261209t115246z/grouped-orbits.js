function experiment(){
 const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],norm=([x,y])=>x*x+y*y,d=(a,b)=>norm([a[0]-b[0],a[1]-b[1]]),key=z=>z.join(","),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 const orbit=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]];
 const output=[];
 for(const big of [[101,109,113,137],[1009,1013,1021,1033]]){
 const ps=[5,13,17,29,...big],q=ps.reduce((a,b)=>a*BigInt(b),1n);
 const gs=ps.map(p=>{for(let x=1;x*x<p;x++)for(let y=1;y*y<=p-x*x;y++)if(x*x+y*y===p)return [x,y];throw Error("prime")});
 const divides=(z,i)=>{const [x,y]=mul(z,[gs[i][0],-gs[i][1]]);return x%ps[i]===0&&y%ps[i]===0};
 function pool(c,t){
 const r=t>>1,s=t&1,full=ps.map((_,i)=>c===0?(i<4?(i>>1)===r:((i-4)>>1)===s):(i<4?(i&1)===r:(i&1)===s));
 let g=[1,0];for(let i=0;i<8;i++)if(full[i])g=mul(g,gs[i]);
 const z=[];for(let x=-24;x<=24;x++)for(let y=-24;y<=24;y++){if(Math.abs(x+y)%2!==c)continue;const a=mul(g,[x,y]);if(ps.some((_,i)=>divides(a,i)!==full[i]))continue; if(a[0]>0&&a[1]>=0)z.push(a)}
 return z.sort((a,b)=>norm(a)-norm(b)||a[0]-b[0]||a[1]-b[1]);
 }
 const all=[0,1].map(c=>[0,1,2,3].map(t=>pool(c,t)));
 const flatten=A=>A.flatMap(t=>t.flatMap(orbit));
 function evaluate(A){
 const P=A.map(flatten),n=P[0].length;const pins=P.map(c=>c.map(()=>new Set())),k=new Map();let g=0,shared=0;
 if(new Set(P.flat().map(key)).size!==2*n)throw Error("disjoint");
 const maxN=Math.max(...P.flat().map(norm));if(4n*BigInt(maxN)>=q)throw Error("radius");
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
 const a=P[0][i],b=P[1][j],v=d(a,b);if(!Number.isSafeInteger(v)||v<=0)throw Error("unsafe");g=gcd(g,v);k.set(v,(k.get(v)||0)+1);pins[0][i].add(v);pins[1][j].add(v);
 const t=Math.floor(i/(n/4)),s=Math.floor(j/(n/4));if(v%ps[2*(t>>1)+(s>>1)]||v%ps[4+2*(t&1)+(s&1)])throw Error("shared");shared++;
 }
 const pc=pins.flat().map(s=>s.size);
 return {K:k.size,gcd:g,maxN,shared,pinnedDeficit:2*n*n-pc.reduce((a,b)=>a+b,0),minPin:Math.min(...pc),maxPin:Math.max(...pc),maxFiber:Math.max(...k.values())};
 }
 // Entire color is rebuilt by deterministic best marginal collision score.
 // For each orbit of fixed pins use one representative, valid by unit symmetry.
 function rebuild(fixed,pools,count,mode){
 const fixedRep=fixed.flat(),fixedAll=flatten(fixed);
 const seen=fixedRep.map(()=>new Set()),global=new Set(),selected=pools.map(()=>[]),used=pools.map(()=>new Set());
 const candidates=pools.map(p=>p.map(z=>{const lab=fixedRep.map(a=>[...new Set(orbit(z).map(b=>d(a,b)))]);const own=fixedAll.length-new Set(fixedAll.map(a=>d(a,z))).size;return {z,lab,own,all:[...new Set(lab.flat())]}}));
 let scans=0;
 for(let step=0;step<4*count;step++){
 let best=null;
 for(let t=0;t<4;t++){if(selected[t].length>=count)continue;for(let i=0;i<candidates[t].length;i++){if(used[t].has(i))continue;const a=candidates[t][i];let deficit=a.own;
 for(let j=0;j<a.lab.length;j++){deficit+=4-a.lab[j].length;for(const v of a.lab[j])if(seen[j].has(v))deficit++}
 let newK=0;for(const v of a.all)if(!global.has(v))newK++;
 const score=mode==="pin"?[deficit,-newK,-norm(a.z)]:[-newK,deficit,-norm(a.z)];
 scans++;if(!best||score[0]>best.score[0]||score[0]===best.score[0]&&(score[1]>best.score[1]||score[1]===best.score[1]&&score[2]>best.score[2]))best={t,i,a,score};
 }}
 if(!best)throw Error("pool exhausted");const {t,i,a}=best;used[t].add(i);selected[t].push(a.z);for(let j=0;j<a.lab.length;j++)for(const v of a.lab[j])seen[j].add(v);for(const v of a.all)global.add(v);
 }
 return {selected,scans};
 }
 for(const count of [2,4,8]){
 const initial=all.map(c=>c.map(t=>t.slice(0,count))),base=evaluate(initial),n=16*count,cap=base.maxN*4;
 const pools=all.map(c=>c.map(t=>t.filter(z=>norm(z)<=cap)));
 for(const mode of ["pin","palette"]){
 let A=initial,best=base,scans=0,trace=[];
 for(let step=0;step<6;step++){
 const c=step%2,r=rebuild(A[1-c],pools[c],count,mode);scans+=r.scans;const candidate=A.slice();candidate[c]=r.selected;const m=evaluate(candidate);
 const accept=m.gcd===1&&(mode==="pin"?m.pinnedDeficit>best.pinnedDeficit||m.pinnedDeficit===best.pinnedDeficit&&m.K<best.K:m.K<best.K||m.K===best.K&&m.pinnedDeficit>best.pinnedDeficit);
 trace.push({color:c,accept,metrics:m});if(accept){A=candidate;best=m}
 }
 output.push({ps,gs,q:String(q),n,count,mode,cap,poolSizes:pools.map(c=>c.map(t=>t.length)),baseline:base,final:best,trace,scans,initial,A});
 }
 }
 }
 return output;
}
console.log(JSON.stringify(experiment(),null,2));
