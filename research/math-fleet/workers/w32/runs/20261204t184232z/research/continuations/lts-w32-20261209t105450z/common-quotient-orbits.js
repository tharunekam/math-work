function experiment(){
 const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], norm=([x,y])=>x*x+y*y, d=(a,b)=>norm([a[0]-b[0],a[1]-b[1]]),key=v=>v.join(","), gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 let seed=661092;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const results=[];
 for(const big of [[101,109,113,137],[1009,1013,1021,1033]]){
 const ps=[5,13,17,29,...big],gens=ps.map(p=>{for(let x=1;x*x<p;x++)for(let y=1;y*y<=p-x*x;y++)if(x*x+y*y===p)return [x,y];throw Error("not split")});
 const div=(z,i)=>{const [x,y]=mul(z,[gens[i][0],-gens[i][1]]);return x%ps[i]===0&&y%ps[i]===0};
 const q=ps.reduce((a,b)=>a*BigInt(b),1n);
 function candidates(color,type){
 let r=type>>1,c=type&1,full=ps.map((_,i)=>color===0?(i<4?i>>1===r:(i-4)>>1===c):(i<4?(i&1)===r:(i&1)===c));
 // explicit parentheses: bitshift has higher precedence than equality.
 let g=[1,0];for(let i=0;i<8;i++)if(full[i])g=mul(g,gens[i]);
 let out=[];for(let x=-16;x<=16;x++)for(let y=-16;y<=16;y++){if((Math.abs(x+y)%2)!==color)continue;const z=mul(g,[x,y]);if(ps.some((_,i)=>div(z,i)!==full[i]))continue;out.push(z)}
 out.sort((a,b)=>norm(a)-norm(b)||a[0]-b[0]||a[1]-b[1]);const used=new Set(),orbits=[];for(const z of out){if(used.has(key(z)))continue;const [x,y]=z,orb=[[x,y],[-y,x],[-x,-y],[y,-x]];if(new Set(orb.map(key)).size!==4)throw Error('orbit');for(const v of orb)used.add(key(v));orbits.push(orb)}return orbits;
 }
 const pool=[0,1].map(c=>[0,1,2,3].map(t=>candidates(c,t)));
 for(const quota of [8,16,32]){
 const n=4*quota, initial=pool.map(c=>c.flatMap(a=>a.slice(0,quota/4).flat()));
 const cap=Math.max(...initial.flat().map(norm))*2;
 const cand=pool.map(c=>c.map(a=>a.filter(z=>norm(z[0])<=cap)));
 function evaluate(A){
 let all=new Map(),pin=[Array.from({length:n},()=>new Set()),Array.from({length:n},()=>new Set())],g=0,shared=0, cross=new Map(),maxN=Math.max(...A.flat().map(norm));
 if(new Set(A.flat().map(key)).size!==2*n)throw Error("overlap");
 if(4n*BigInt(maxN)>=q)throw Error("subperiod");
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
 const a=A[0][i],b=A[1][j],k=d(a,b);if(!Number.isSafeInteger(k)||!k)throw Error("safe");
 const slot1=2*(Math.floor(i/quota)>>1)+(Math.floor(j/quota)>>1),slot2=4+2*(Math.floor(i/quota)&1)+(Math.floor(j/quota)&1);
 if(k%ps[slot1]||k%ps[slot2])throw Error("shared");
 shared++;
 all.set(k,(all.get(k)||0)+1);pin[0][i].add(k);pin[1][j].add(k);g=gcd(g,k);let s=cross.get(k)||new Set();s.add(Math.floor(i/quota)*4+Math.floor(j/quota));cross.set(k,s);
 }
 const pins=pin.flat().map(s=>s.size);
 return {K:all.size,gcd:g,shared,maxN,minPin:Math.min(...pins),maxPin:Math.max(...pins),pinnedDeficit:2*n*n-pins.reduce((a,b)=>a+b,0),maxFiber:Math.max(...all.values()),crossLabels:[...cross.values()].filter(s=>s.size>1).length,crossDeficit:[...cross.values()].reduce((a,s)=>a+s.size-1,0)};
 }
 const baseline=evaluate(initial);
 for(const mode of ["orbit-palette","orbit-pin"]){
 let A=initial.map(c=>c.map(z=>z.slice())),best=baseline,accepted=0,trials=0;
 for(let step=0;step<700;step++){
 const color=rng(2),idx=4*rng(n/4),t=Math.floor(idx/quota),poolT=cand[color][t],v=poolT[rng(poolT.length)];
 if(A[color].some(z=>v.some(w=>key(z)===key(w))))continue;
 const old=A[color].slice(idx,idx+4);A[color].splice(idx,4,...v);
 const now=evaluate(A);trials++;
 const better=mode==="orbit-palette"?now.K<best.K||now.K===best.K&&now.pinnedDeficit>best.pinnedDeficit:now.pinnedDeficit>best.pinnedDeficit||now.pinnedDeficit===best.pinnedDeficit&&now.K<best.K;
 if(better){best=now;accepted++}else A[color].splice(idx,4,...old);
 }
 results.push({ps,gens,quota,n,mode,q:String(q),cap,baseline,final:best,accepted,trials,A: A[0],B:A[1]});
 }
 }
 }
 return {results};
}
console.log(JSON.stringify(experiment(),null,2));
