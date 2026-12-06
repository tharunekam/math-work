function experiment(){
 const cases=[], blocks=[[[5,13,17],[41,53,61]],[[5,13,17],[101,109,113]],[[17,29,37],[149,157,173]]];
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)};
 const norm=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
 const root=p=>{for(let r=1;r<p;r++)if((r*r+1)%p===0)return r;throw Error("not split")};
 const mod=(x,p)=>((x%p)+p)%p;
 function summary(A,B,ps){
   const D=new Set(), E=new Set(), counts=[0,0,0,0], hitHist={}, assignments={}, reps=new Map();let gg=0, max=0;
   for(const a of A)for(const b of B){const t=norm(a,b);if(t===0)throw Error("overlap");D.add(t);gg=gcd(gg,t);max=Math.max(max,t);let u=ps[0].filter(p=>t%p===0),v=ps[1].filter(p=>t%p===0);counts[(u.length?1:0)+(v.length?2:0)]++;if(u.length&&v.length){E.add(t);const d=u[0]*v[0];assignments[d]=(assignments[d]||0)+1;}let d=[...u,...v].reduce((x,y)=>x*y,1);hitHist[d]=(hitHist[d]||0)+1;reps.set(t,(reps.get(t)||0)+1)}
   return {K:D.size,palette:[...D].sort((a,b)=>a-b),gcd:gg,maxNorm:max,coverage:counts[3],counts,coveredPalette:E.size,assignments,hitHist,maxMultiplicity:Math.max(...reps.values())}
 }
 for(const ps of blocks)for(const n of [16,32,64,128]){
   const R=Math.ceil(Math.sqrt(8*n)), pool=[[],[]];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(x*x+y*y<=R*R)pool[mod(x+y,2)].push([x,y]);
   for(const P of pool)P.sort((a,b)=>norm(a,[0,0])-norm(b,[0,0])||a[0]-b[0]||a[1]-b[1]);
   let A=pool[0].slice(0,n),B=pool[1].slice(0,n),baseline=summary(A,B,ps);
   function choose(P,Q){return P.map((a,i)=>{let both=0,hits=0;for(const b of Q){const t=norm(a,b);let u=ps[0].reduce((s,p)=>s+(t%p===0?1:0),0),v=ps[1].reduce((s,p)=>s+(t%p===0?1:0),0);both+=Number(u>0&&v>0);hits+=u+v;}return {a,i,both,hits}}).sort((a,b)=>b.both-a.both||b.hits-a.hits||a.i-b.i).slice(0,n).map(z=>z.a)}
   let iterations=[];for(let i=0;i<6;i++){A=choose(pool[0],B);B=choose(pool[1],A);const s=summary(A,B,ps);iterations.push([s.coverage,s.K]);}
   const s=summary(A,B,ps);let best=Infinity, pair;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let d=norm(A[i],A[j]);if(d<best){best=d;pair=[A[i],A[j]]}}
   const ds=ps[0].flatMap(p=>ps[1].map(q=>p*q));let common=0;for(const b of B)if(pair.every(a=>ds.some(d=>norm(a,b)%d===0)))common++;
   let bound=0;for(const d of ds)for(const e of ds){const l=d*e/gcd(d,e),g=gcd(gcd(d,e),best),idx=d*e/g;const m=ps.flat().filter(p=>l%p===0).length;bound+=2**m*(2+8*R*R/idx)}
   if(common>bound+1e-9)throw Error("wedge bound");
   // Independent recount by split-coordinate divisibility and dot product; all pairs.
   const hist=new Map();let cov=0,common2=0;const hit=(a,b,p)=>{const r=root(p);return mod(a[0]+r*a[1],p)===mod(b[0]+r*b[1],p)||mod(a[0]-r*a[1],p)===mod(b[0]-r*b[1],p)};
   for(const a of A)for(const b of B){const t=a[0]**2+a[1]**2+b[0]**2+b[1]**2-2*(a[0]*b[0]+a[1]*b[1]);hist.set(t,(hist.get(t)||0)+1);for(const p of ps.flat())if(hit(a,b,p)!==(t%p===0))throw Error("residue mismatch");cov+=Number(ps.every(block=>block.some(p=>hit(a,b,p))))}
   for(const b of B)if(pair.every(a=>ps.every(block=>block.some(p=>hit(a,b,p)))))common2++;
   if(cov!==s.coverage||common2!==common||JSON.stringify([...hist.keys()].sort((a,b)=>a-b))!==JSON.stringify(s.palette))throw Error("recount mismatch");
   cases.push({ps,n,R,pool:pool.map(x=>x.length),baseline:{K:baseline.K,coverage:baseline.coverage},iterations,A,B,...s,closestPair:pair,closestNorm:best,closestCommonNeighbors:common,closestCommonUpper:bound,recount:true});
 }
 // Exhaustive local common-neighbor counts for all relative displacements
 // in F_p^2, using independent split coordinates; O(p^4), small p.
 let localChecks=0;for(const p of [5,13,17])for(let x=0;x<p;x++)for(let y=0;y<p;y++){let count=0;for(let u=0;u<p;u++)for(let v=0;v<p;v++)if((u*u+v*v)%p===0&&((u-x)**2+(v-y)**2)%p===0)count++;let r=root(p),a=mod(x+r*y,p)===0,b=mod(x-r*y,p)===0;let want=a&&b?2*p-1:a||b?p:2;if(count!==want)throw Error("local formula");localChecks++}
 return {cases,localChecks,totalPairs:cases.reduce((s,c)=>s+c.n*c.n,0)}
}
console.log(JSON.stringify(experiment(),null,2));
