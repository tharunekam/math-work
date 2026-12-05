export function verifyPhysicalAncestorConflict(g,flags,w){
 const N=g.N,physical=flags.slice(w.fragment*N,(w.fragment+1)*N),proofs=new Map((w.steps||[]).map(([x,v,r],k)=>[x,[v,r,k]])),roots=new Map,derived=[],known=new Set;
 const powers=[1,3,9,27,81,243,729],add=(a,b)=>powers.reduce((n,p)=>n+p*((Math.floor(a/p)+Math.floor(b/p))%3),0),sub=(a,b)=>add(a,add(b,b)),repr=a=>Math.min(a,add(a,a));
 const initial=[];for(let x=0;x<N;x++)if(physical[x]===1)initial.push(x);
 const pivots=Array(7).fill(null),rankPoints=[initial[0]];for(const x of initial.slice(1)){const u=powers.map(p=>Math.floor(sub(x,initial[0])/p)%3);for(let i=0;i<7;i++)if(u[i]){const c=u[i];if(!pivots[i]){pivots[i]=u.map(v=>v*c%3);rankPoints.push(x);break;}for(let k=i;k<7;k++)u[k]=(u[k]+6-c*pivots[i][k])%3;}if(rankPoints.length===5)break;}
 function establish(x,v,max){
  if(known.has(x+','+v))return;if(physical[x]===v){roots.set(x,v);known.add(x+','+v);return;}const row=proofs.get(x);if(physical[x]||!row||row[0]!==v||row[2]>=max)throw Error('Physical antecedent missing '+[x,v]);rule(x,v,row[1],row[2]);known.add(x+','+v);
 }
 function rule(x,v,why,max){
  const type=why[0];if(type==='native line'){const[,a,b]=why;if(new Set([x,a,b]).size!==3||g.D[sub(a,b)]!==add(add(a,b),x))throw Error('Incorrect native triple');establish(a,1,max);establish(b,v,max);}
  else if(type==='intersection third'||type==='exact vector intersection'){const[,s,i,a,b]=why,h=g.hosts.find(q=>q.support===s&&q.id===i);if(rankPoints.length!==5||!h||a===b||!h.space.includes(repr(sub(a,b))))throw Error('Unproved distinct vector secant');const c=sub(g.D[sub(a,b)],add(a,b));if(type==='intersection third'?(v!==1||x!==c):v!==2||[a,b,c].includes(x)||!h.space.includes(repr(sub(x,a))))throw Error('Invalid vector intersection point');establish(a,1,max);establish(b,1,max);}
  else if(type==='full plane'){const P=[...initial,...(w.steps||[]).slice(0,max).filter(z=>z[1]===1).map(z=>z[0])];if(v!==2||new Set(P).size!==27||P.includes(x))throw Error('Unproved full plane');for(const q of P)establish(q,1,max);}
  else throw Error('Unknown physical reason '+type);derived.push([x,v,why]);
 }
 const L=(w.steps||[]).length;if(w.kind==='28 points'){if(new Set(w.points).size!==28)throw Error('Incomplete capacity contradiction');for(const x of w.points)establish(x,1,L);}
 else{if(new Set([0,w.observed,w.deduced]).size!==3)throw Error('No membership disagreement');establish(w.point,w.observed,L);rule(w.point,w.deduced,w.why,L);}
 return{fragment:w.fragment,terminal:w.kind||w.point,rank_four:rankPoints,input_facts:[...roots],verified_steps:derived};
}
