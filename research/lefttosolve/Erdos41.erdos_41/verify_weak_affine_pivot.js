"use strict";
function verify(){
 const stats={rows:0,sidon:0,weak:0,triples:0,collisions:0,graphs:0,edges:0,triangles:0,clean:0,bad:0,affine_fibres:0,cliques:0,pivots:0,retained:0,retained_C4:0,incidence_graphs:0,proper_paths:0,endpoint_pairs:0,three_term_relations:0};
 const check=(p,s)=>{if(!p)throw Error(s)};
 const range=n=>Array.from({length:n},(_,i)=>i);
 function words(A,k,distinct=false){const out=[];function rec(start,arr,s){if(arr.length===k){out.push({w:arr,s});return}for(let i=start;i<A.length;i++)rec(i+(distinct?1:0),[...arr,A[i]],s+A[i]);}rec(0,[],0);return out}
 const choose2=n=>n*(n-1)/2, choose3=n=>n*(n-1)*(n-2)/6;
 const key=(a,b)=>a+","+b;
 const add=(m,k,v)=>{if(!m.has(k))m.set(k,[]);m.get(k).push(v)};
 function inspect(A){A=[...new Set(A)].sort((a,b)=>a-b);stats.rows++;if(new Set(words(A,2).map(x=>x.s)).size!==choose2(A.length+1))return;stats.sidon++;
 const sq=words(A,3,true);if(new Set(sq.map(x=>x.s)).size!==sq.length)return;stats.weak++;stats.triples+=sq.length;
 const n=A.length, sums=new Map();for(let w of words(A,3))add(sums,w.s,w.w);
 const type=w=>new Set(w).size===3?"111":new Set(w).size===2?"21":"3";let counts={C5:0,C4:0,C30:0,C3:0};
 for(let ws of sums.values())for(let i=0;i<ws.length;i++)for(let j=0;j<i;j++){const a=ws[i],b=ws[j],t=[type(a),type(b)].sort().join(":");check(a.every(x=>!b.includes(x)),"disjoint");let c={"111:21":"C5","21:21":"C4","111:3":"C30","21:3":"C3"}[t];check(!!c,"type");counts[c]++;stats.collisions++}
 const R=Object.values(counts).reduce((a,b)=>a+b,0);check(R<=3*n*n,"R bound");
 const D=new Map();for(let a of A)for(let b of A)if(a!==b){check(!D.has(a-b),"Sidon gap");D.set(a-b,[a,b]);}
 for(let lam of [1,2,3,-2,0.5]){
  const P=A,Q=A,adj=new Map(P.map(a=>[a,[]])),ed=new Map(),fibs=new Map();let E=0,disjointEdges=0,clean=0,bad=0,goodKeys=new Set(),badBy=new Map(P.map(a=>[a,0]));
  for(let a of P)for(let b of P)if(a<b){let z=D.get(lam*(a-b));if(z){ed.set(key(a,b),z);ed.set(key(b,a),[z[1],z[0]]);adj.get(a).push(b);adj.get(b).push(a);E++;if(!z.includes(a)&&!z.includes(b))disjointEdges++}}
  for(let s of [1,-1])for(let a of P)for(let q of Q)add(fibs,key(s,q-s*lam*a),a);
  let s2=0,s3=0;for(let b of fibs.values()){s2+=choose2(b.length);s3+=choose3(b.length);if(b.length>=2)stats.affine_fibres++}
  check(s2===2*E,"pair identity");
  let badDis=0,triDis=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
   let a=P[i],b=P[j],c=P[k],z1=ed.get(key(a,b)),z2=ed.get(key(b,c)),z3=ed.get(key(c,a));if(!z1||!z2||!z3)continue;
   stats.triangles++;let pos=[z1[0],z2[0],z3[0]].sort((a,b)=>a-b),neg=[z1[1],z2[1],z3[1]].sort((a,b)=>a-b);check(pos.reduce((a,b)=>a+b,0)===neg.reduce((a,b)=>a+b,0),"triangle equality");
   const balanced=pos.join()===neg.join();let lifts=0;for(let s of [1,-1])for(let q of Q){let t=q-s*lam*a;if(Q.includes(s*lam*b+t)&&Q.includes(s*lam*c+t))lifts++}
   check(lifts===(balanced?1:0),"clean iff unique lift");
   const dis=[ [a,b,z1],[b,c,z2],[c,a,z3] ].every(([u,v,z])=>!z.includes(u)&&!z.includes(v));
   if(dis)triDis++;
   if(balanced){clean++;stats.clean++;goodKeys.add([a,b,c].join());}
   else{bad++;stats.bad++;check(pos.every(x=>!neg.includes(x)),"bad disjoint");check(new Set(pos).size<3||new Set(neg).size<3,"weak repeated");if(dis){badDis++;for(let p of [a,b,c])badBy.set(p,badBy.get(p)+1)}}
  }
  check(clean===s3,"triangle identity");check(bad<=6*R,"exception bound");stats.graphs++;stats.edges+=E;
  if(n<=14)for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
   let V=[P[a],P[b],P[c],P[d]],all=true;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++)if(!goodKeys.has([V[i],V[j],V[k]].join()))all=false;
   if(all){let lifts=0;for(let s of [1,-1])for(let q of Q){let t=q-s*lam*V[0];if(V.every(v=>Q.includes(s*lam*v+t)))lifts++}check(lifts===1,"clean K4 common lift");stats.cliques++}
  }
  if(lam!==2)continue;
  check(disjointEdges===counts.C4,"C4 exact graph");
  for(let a of P){let B=adj.get(a).filter(b=>{let z=ed.get(key(a,b));return !z.includes(a)&&!z.includes(b)});if(!B.length)continue;stats.pivots++;
   let links=new Map(B.map(b=>[b,new Set()]));for(let b of B)for(let x of ed.get(key(a,b)))if(links.has(x)){check(x!==b,"no loop");links.get(b).add(x);links.get(x).add(b)}
   let U=new Set(B),H=[];while(U.size){let v=[...U].sort((a,b)=>[...links.get(a)].filter(x=>U.has(x)).length-[...links.get(b)].filter(x=>U.has(x)).length)[0];let nei=[...links.get(v)].filter(x=>U.has(x));check(nei.length<=4,"degeneracy");H.push(v);U.delete(v);for(let x of nei)U.delete(x)}
   check(5*H.length>=B.length,"retention");stats.retained+=H.length;
   let Hs=new Set(H),c4=0;for(let b of H)for(let c of H)if(b<c){let z=ed.get(key(b,c));if(z&&!z.includes(b)&&!z.includes(c)&&z.every(x=>Hs.has(x))){c4++;check(!goodKeys.has([a,b,c].sort((a,b)=>a-b).join()),"clean C4 killed")}}
   check(c4<=badBy.get(a),"pivot residual bound");stats.retained_C4+=c4;
   const hsums=new Map();for(let w of words(H,3))add(hsums,w.s,w.w);let c3=0,c30=0;for(let w of H){for(let v of hsums.get(3*w)||[]){let t=type(v);if(t==="21")c3++;if(t==="111")c30++}}
   check(c3<=H.length+c4 && c30<=H.length,"residual repeats");
  }
 }
 // Affine incidence independent of coefficient magnitudes: count only paths with three distinct labels.
 for(let [aa,bb,cc] of [[1,1,0],[2,1,0],[3,-2,0],[2,-1,0]]){
  const X=A,Y=A,T=new Set(A),g=X.map(x=>Y.map(y=>aa*x+bb*y+cc).map(z=>T.has(z)?z:null));
  let e=0;for(let row of g)for(let z of row)if(z!==null)e++;
  const L=Array(n).fill(0).map(()=>Array(n).fill(0));for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(g[i][j]!==null)for(let ii=0;ii<n;ii++)if(g[ii][j]!==null&&g[ii][j]!==g[i][j])for(let jj=0;jj<n;jj++)if(g[ii][jj]!==null&&g[ii][jj]!==g[ii][j]&&g[ii][jj]!==g[i][j]){L[i][jj]++;stats.proper_paths++;check(g[i][j]-g[ii][j]+g[ii][jj]===aa*X[i]+bb*Y[jj]+cc,"path sum")}
  for(let r of L)for(let x of r){check(x<=6,"weak path bound");stats.endpoint_pairs++}
  check(e<=16*n||e**3<=768*n**4,"incidence inequality");stats.incidence_graphs++;stats.three_term_relations+=e;
 }
 }
 for(let mask=0;mask<1<<12;mask++)inspect(range(12).filter(i=>mask>>i&1));
 let seed=709081;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 for(let t=0;t<500;t++){let A=new Set();while(A.size<5+rng(6))A.add(rng(2000));inspect([...A]);}
 for(let m=3;m<=6;m++)for(let sign of [1,-1]){let X=range(m).map(i=>32**i),T=32**m;inspect([...X,...X.map(x=>T+sign*2*x)])}
 let a=1,b=32,c=1024,x=32768,u=1048576;let planted=[a,b,c,x,x-2*(a-b),x-2*(b-c),u,u-2*(c-a)];inspect(planted);
 for(let t=1;t<=10;t++)inspect(planted.map(x=>x*t+17*t));
 check(stats.bad>0&&stats.clean>0&&stats.cliques>0&&stats.pivots>0,"nonvacuity");return stats;
}
console.log(JSON.stringify(verify()));
