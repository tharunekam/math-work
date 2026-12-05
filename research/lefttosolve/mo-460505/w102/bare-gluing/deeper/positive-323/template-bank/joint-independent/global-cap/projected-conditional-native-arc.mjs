export function conditionedArc(domains,fixed) {
 const N=2187,ADD=new Uint16Array(N*N),NEG=[],point=[];
 for(let x=0;x<N;x++)for(let y=0;y<N;y++)ADD[x*N+y]=(x+y)%3+3*ADD[(x/3|0)*N+(y/3|0)];
 for(let x=0;x<N;x++){NEG[x]=ADD[x*N+x];point[x]=1n<<BigInt(x);}
 const add=(a,b)=>ADD[a*N+b],rep=d=>Math.min(d,NEG[d]),mask=ds=>ds.reduce((r,d)=>r|point[d],0n),eq=[[38,85],[119,1310],[314,1260],[423,460],[870,884]];
 function points(ds){const out=new Set(ds);for(const[a,b]of eq)if(out.has(a)||out.has(b)){out.add(a);out.add(b);}return [...out];}
 function secants(xs){let m=0n;for(let i=1;i<xs.length;i++)for(let j=0;j<i;j++)m|=point[rep(add(xs[i],xs[j]))]|point[rep(add(xs[i],NEG[xs[j]]))];return m;}
 const base=points([1,...fixed.flatMap(r=>r.short)]),long=mask(fixed.flatMap(r=>r.cells.filter(e=>e[1]).map(e=>e[0])));
 let groups=domains.map(([i,rows])=>{
   const classes=new Map;
   for(const m of rows){const key=m.space.join(',')+'/'+m.short.join(',');if(classes.has(key)){classes.get(key).ids.push(m.id);continue;}
     const X=points([...base,...m.short]),S=mask(X),B=secants(X),L=mask(m.cells.filter(c=>c[1]).map(c=>c[0]))|long;
     if(S&(B|L))continue;
     classes.set(key,{H:mask(m.space),Q:mask(m.short),S,B,L,ids:[m.id]});
   }
   return [i,[...classes.values()]];
 });
 function compatible(a,b){const z=a.H&b.H;return !(z&(z-1n))&&!(z&(~a.Q|~b.Q))&&!(a.S&(b.L|b.B))&&!(b.S&(a.L|a.B));}
 const rounds=[],proofs=[];
 for(;;){const next=[],local=[];for(const [i,A]of groups){const kept=[];for(const a of A){let missing=null;for(const [j,B]of groups)if(j!==i&&!B.some(b=>compatible(a,b))){missing=j;break;}if(missing!==null){proofs.push([rounds.length,i,a.ids,missing]);}else kept.push(a);}next.push([i,kept]);local.push([i,A.length-kept.length]);}
   const removed=local.reduce((n,e)=>n+e[1],0);groups=next;if(!removed)break;rounds.push(local.filter(x=>x[1]));if(groups.some(p=>!p[1].length))break;
 }
 return {round_counts:rounds,eliminations:proofs,domains:groups.map(([i,ds])=>[i,ds.flatMap(g=>g.ids).sort((a,b)=>a-b)])};
}
