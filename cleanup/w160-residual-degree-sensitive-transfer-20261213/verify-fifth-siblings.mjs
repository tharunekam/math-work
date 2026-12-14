import {readFileSync} from 'node:fs';
function search(pair, graph, fourth){
 const sum=a=>a.reduce((x,y)=>x+y,0n),abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),norm=x=>{const d=x.reduce(gcd,0n);return x.map(v=>v/d)},dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
 const ck=(b,m)=>{if(!b)throw Error(m)};
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),p:a.split(",").map((x,i)=>BigInt(x)+BigInt(b.split(",")[i]))}));
 ck(rows.length===524&&fourth.unresolved.length===14,"inputs");
 const units=[[[2,0,0],[1,1,0],[1,0,1]],[[1,1,0],[0,2,0],[0,1,1]],[[1,0,1],[0,1,1],[0,0,2]],[[1,1,0],[0,1,1],[1,0,1]]];
 let mats=[[[1,0,0],[0,1,0],[0,0,1]]];for(let k=0;k<5;k++)mats=mats.flatMap(A=>units.map(B=>B.map(row=>[0,1,2].map(j=>row.reduce((s,x,i)=>s+x*A[i][j],0)))));
 const base=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]];
 const weights=[];for(let s=2;s<=10;s++)for(let a=1;a<s;a++)if(gcd(BigInt(a),BigInt(s-a))===1n)weights.push([a,s-a]);
 const cross=(a,b)=>sum(graph.edges.map(([i,j])=>a[i]*b[j]+a[j]*b[i]));
 const cop=M=>{for(let i=0;i<3;i++)if(M[i][i]<0n)return false;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(M[i][j]<0n&&M[i][j]**2n>M[i][i]*M[j][j])return false;for(let i=0;i<3;i++){const j=(i+1)%3,k=(i+2)%3;if(M[i][j]<0n&&M[i][k]<0n){const a=M[i][i],p=-M[i][j],q=-M[i][k],P=a*M[j][j]-p*p,Q=a*M[k][k]-q*q,T=p*q-a*M[j][k];return T<=0n||T*T<=P*Q}}return true};
 function clip(poly,L){let out=[];for(let i=0;i<poly.length;i++){let a=poly[i],b=poly[(i+1)%poly.length],u=dot(a,L),v=dot(b,L);if(u>=0n)out.push(a);if(u*v<0n)out.push(norm(a.map((x,j)=>abs(v)*x+abs(u)*b[j])))}return out.filter((a,i)=>!i||a.join()!=out[i-1].join()).filter((a,i,r)=>i!==r.length-1||i===0||a.join()!=r[0].join())}
 let trials=0,fanChecks=0,mixtures=0,targets=0,quarters=0,completeFourth=0;const results=[];
 for(const parent of fourth.unresolved){
 const certified=new Set(parent.pieces.map(x=>x.q));
 const missing=[...new Set([...certified].map(q=>Math.floor(q/4)))].flatMap(q=>[0,1,2,3].map(x=>4*q+x)).filter(q=>!certified.has(q));
 const r=parent.ids.map(i=>rows[i]),D0=2n*r.reduce((a,b)=>a*b.n,1n),C0=r.map(v=>v.p.map(x=>x*(D0/v.n))),D=32n*D0;
 for(const q4 of missing){
 targets++;const orders=[],seen=new Set();const add=o=>{if(!seen.has(o.join())){seen.add(o.join());orders.push(o)}};
 for(const w of parent.pieces.filter(w=>Math.floor(w.q/4)===Math.floor(q4/4)))add(w.order);
 for(const w of parent.pieces)add(w.order);
 const seeds=[...orders];for(const o of seeds.slice(0,2))for(let i=0;i<15;i++){let b=[...o];[b[i],b[i+1]]=[b[i+1],b[i]];add(b)}
 const pieces=[];
 for(let q=4*q4;q<4*q4+4;q++){
 const C=mats[q].map(v=>Array.from({length:16},(_,j)=>sum(v.map((a,i)=>BigInt(a)*C0[i][j]))));
 function tryOrder(order){trials++;let pre=[0n,0n,0n];const leaves=[];for(const j of order){const next=pre.map((x,i)=>x+C[i][j]),L=pre.map(x=>D/2n-x),R=next.map(x=>x-D/2n);pre=next;if(R.every(x=>x===0n))return null;const poly=clip(clip(base,L),R);if(!poly.length)continue;
 const vs=poly.map(x=>{const cap=Array.from({length:16},(_,j)=>sum(C.map((c,i)=>x[i]*c[j]))),d=D*sum(x),half=Array(16).fill(0n);let rem=d/2n;for(const i of order){half[i]=cap[i]<rem?cap[i]:rem;rem-=half[i]}ck(rem===0n,"mass");return {d,half,other:cap.map((v,i)=>v-half[i])}});
 const fans=[];for(let i=1;i<Math.max(2,poly.length-1);i++){const ids=[0,Math.min(i,poly.length-1),Math.min(i+1,poly.length-1)],v=ids.map(j=>vs[j]),M=v.map(a=>v.map(b=>a.d*b.d-25n*cross(a.half,b.half)));fanChecks++;let mode=0,S=M;if(!cop(M)){const N=v.map(a=>v.map(b=>a.d*b.d-25n*cross(a.other,b.other)));mode=1;S=N;if(!cop(N)){let ok=false;for(const [a,b] of weights){mixtures++;S=M.map((row,i)=>row.map((z,j)=>BigInt(a)*z+BigInt(b)*N[i][j]));if(cop(S)){mode=[a,b];ok=true;break}}if(!ok)return null}}fans.push({ids,mode,slack:S.map(a=>a.map(String))})}leaves.push({pivot:j,barycentric:poly.map(a=>a.map(String)),fans})}return leaves}
 for(const order of orders){let leaves=tryOrder(order);if(leaves){pieces.push({q,order,leaves});quarters++;break}}
 }
 if(pieces.length===4)completeFourth++;results.push({ids:parent.ids,q4,pieces})
 }
 }
 return {targets,quarters,completeFourth,trials,fanChecks,mixtures,results};
}
const [p,g,f]=process.argv.slice(2).map(x=>readFileSync(x,'utf8'));console.log(JSON.stringify(search(p,JSON.parse(g),JSON.parse(f)),null,2));
