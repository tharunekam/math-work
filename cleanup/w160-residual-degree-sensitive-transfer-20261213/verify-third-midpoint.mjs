import {readFileSync} from 'node:fs';
function search(pair,graph,rep,old,first){
 const sum=x=>x.reduce((a,b)=>a+b,0n),ck=(b,m)=>{if(!b)throw Error(m)};
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),p:a.split(",").map((x,i)=>BigInt(x)+BigInt(b.split(",")[i]))}));
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),norm=x=>{const g=x.reduce(gcd,0n);return x.map(t=>t/g)};
 const dot=(a,b)=>sum(a.map((x,i)=>x*b[i])),cross=(a,b)=>sum(graph.edges.map(([i,j])=>a[i]*b[j]+a[j]*b[i]));
 const cop=M=>{for(let i=0;i<3;i++)if(M[i][i]<0n)return false;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(M[i][j]<0n&&M[i][j]**2n>M[i][i]*M[j][j])return false;for(let i=0;i<3;i++){const j=(i+1)%3,k=(i+2)%3;if(M[i][j]<0n&&M[i][k]<0n){const a=M[i][i],p=-M[i][j],q=-M[i][k],P=a*M[j][j]-p*p,Q=a*M[k][k]-q*q,T=p*q-a*M[j][k];return T<=0n||T*T<=P*Q}}return true};
 function clip(poly,L){const out=[];for(let i=0;i<poly.length;i++){let a=poly[i],b=poly[(i+1)%poly.length],u=dot(a,L),v=dot(b,L);if(u>=0n)out.push(a);if(u*v<0n)out.push(norm(a.map((x,j)=>abs(v)*x+abs(u)*b[j])))}return out.filter((a,i)=>!i||a.join()!=out[i-1].join()).filter((a,i,r)=>i!==r.length-1||i===0||a.join()!=r[0].join())}
 const base=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]],pending=new Map(old.unresolved.map(w=>[w.ids.join(","),w]));ck(pending.size===26&&rows.length===524,"inputs");
 const units=[[[2,0,0],[1,1,0],[1,0,1]],[[1,1,0],[0,2,0],[0,1,1]],[[1,0,1],[0,1,1],[0,0,2]],[[1,1,0],[0,1,1],[1,0,1]]];
 const quarters=units.flatMap(A=>units.map(B=>B.map(row=>[0,1,2].map(j=>row.reduce((s,x,i)=>s+x*A[i][j],0)))));const thirds=quarters.flatMap(A=>units.map(B=>B.map(row=>[0,1,2].map(j=>row.reduce((s,x,i)=>s+x*A[i][j],0)))));const firstMap=new Map(first.unresolved.map(w=>[w.ids.join(','),w]));let quartersCovered=0,missing=0;
 const weights=[];for(let s=2;s<=10;s++)for(let a=1;a<s;a++)if(gcd(BigInt(a),BigInt(s-a))===1n)weights.push([a,s-a]);
 let trials=0,fanChecks=0,mixtures=0;const witnesses=[],unresolved=[];
 for(const w of rep.witnesses){if(!pending.has(w.ids.join(",")))continue;
 const r=w.ids.map(i=>rows[i]),D0=2n*r.reduce((a,b)=>a*b.n,1n),C0=r.map(v=>v.p.map(x=>x*(D0/v.n))),D=8n*D0,p=w.capacity.map(BigInt),h=w.half.map(BigInt);let C;
 const start=Array.from({length:16},(_,i)=>i).sort((i,j)=>{const t=h[j]*(p[i]||1n)-h[i]*(p[j]||1n);return t>0n?1:t<0n?-1:i-j});
 const tryOrder=order=>{trials++;let pre=[0n,0n,0n];const leaves=[];for(const j of order){const next=pre.map((x,i)=>x+C[i][j]),L=pre.map(x=>D/2n-x),R=next.map(x=>x-D/2n);pre=next;if(R.every(x=>x===0n))return null;const poly=clip(clip(base,L),R);if(!poly.length)continue;
 const vs=poly.map(x=>{const cap=Array.from({length:16},(_,j)=>sum(C.map((c,i)=>x[i]*c[j]))),d=D*sum(x),half=Array(16).fill(0n);let rem=d/2n;for(const i of order){half[i]=cap[i]<rem?cap[i]:rem;rem-=half[i]}ck(rem===0n,"mass");return {d,half,other:cap.map((v,i)=>v-half[i])}});
 const fans=[];for(let i=1;i<Math.max(2,poly.length-1);i++){const ids=[0,Math.min(i,poly.length-1),Math.min(i+1,poly.length-1)],v=ids.map(j=>vs[j]),M=v.map(a=>v.map(b=>a.d*b.d-25n*cross(a.half,b.half)));fanChecks++;let mode=0,S=M;if(!cop(M)){const N=v.map(a=>v.map(b=>a.d*b.d-25n*cross(a.other,b.other)));mode=1;S=N;if(!cop(N)){let ok=false;for(const [a,b] of weights){mixtures++;S=M.map((row,i)=>row.map((z,j)=>BigInt(a)*z+BigInt(b)*N[i][j]));if(cop(S)){mode=[a,b];ok=true;break}}if(!ok)return null}}fans.push({ids,mode,slack:S.map(a=>a.map(String))})}leaves.push({pivot:j,barycentric:poly.map(a=>a.map(String)),fans})}return leaves};
 let found=null;const orders=[start],seen=new Set([start.join()]);const add=o=>{if(!seen.has(o.join())){seen.add(o.join());orders.push(o)}};
 for(let gap=1;gap<16;gap++)for(let i=0;i+gap<16;i++){let j=i+gap;const order=[...start];[order[i],order[j]]=[order[j],order[i]];add(order)}
 for(let i=0;i<16;i++)for(let j=0;j<16;j++)if(i!==j){const o=[...start];o.splice(j,0,o.splice(i,1)[0]);add(o)}
 const prior=pending.get(w.ids.join(",")),prior1=firstMap.get(w.ids.join(","));ck(!!prior1,"missing first");const coveredQ=new Set(prior.pieces.map(p=>p.q)),covered1=new Set(prior1.pieces.map(p=>p.q));for(const p of [...prior.pieces,...prior1.pieces])add(p.order);const pieces=[];let needed=0;for(let q=0;q<64;q++){if(coveredQ.has(Math.floor(q/4))||covered1.has(Math.floor(q/16)))continue;needed++;missing++;C=thirds[q].map(v=>Array.from({length:16},(_,j)=>sum(v.map((a,i)=>BigInt(a)*C0[i][j]))));found=null;for(const order of orders){const leaves=tryOrder(order);if(leaves){found={q,order,leaves};break}}if(found){pieces.push(found);quartersCovered++}}if(pieces.length===needed)witnesses.push({ids:w.ids,pieces});else unresolved.push({ids:w.ids,pieces})}
 ck(witnesses.length+unresolved.length===pending.size,"partition");
 return {tested:pending.size,missing,trials,fanChecks,mixtures,quartersCovered,covered:witnesses.length,failed:unresolved.length,witnesses,unresolved}
}
const [p,g,r,o,f]=process.argv.slice(2).map(x=>readFileSync(x,'utf8'));console.log(JSON.stringify(search(p,JSON.parse(g),JSON.parse(r),JSON.parse(o),JSON.parse(f)),null,2));
