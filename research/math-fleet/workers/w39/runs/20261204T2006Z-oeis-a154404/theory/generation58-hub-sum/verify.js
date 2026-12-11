// W39 generation 58. Run: node verify.js
function verify(rows){
 const assert=(v,m)=>{if(!v)throw Error(m||"assert")};
 const sum=a=>a.reduce((x,y)=>x+y,0),prod=a=>a.reduce((x,y)=>x*y,1),cart=ds=>ds.reduce((a,d)=>a.flatMap(x=>d.map(y=>[...x,y])),[[]]);
 const H=4,T=3,U=3,L=H*T-U;
 // Independent weighted-profile enumeration: sorted raw weights, using exact feasibility.
 function profiles(d,a,e){let raw=0,set=new Set();
 function rec(x,lo,b){if(x.length===d){let s=sum(x),q=sum(x.map(v=>Math.floor(v/H)));if(s-H*Math.min(a,q)<=e){raw++;set.add(x.map(v=>Math.min(L,v)).join())}return}
 for(let v=lo;v<=Math.floor(b/(d-x.length));v++)rec([...x,v],v,b-v)}
 rec([],0,H*a+e);return {raw,set}}
 // Independent enumeration of multisets of (unary,edge) allocations.
 function byPairs(d,a,e){let set=new Set(),count=0,types=cart([Array.from({length:a+1},(_,i)=>i),Array.from({length:e+1},(_,i)=>i)]);
 function rec(x,start,u,b){if(x.length===d){count++;set.add(x.slice().sort((x,y)=>x-y).join());return}for(let i=start;i<types.length;i++){let [c,f]=types[i];if(c<=u&&f<=b)rec([...x,Math.min(L,H*c+f)],i,u-c,b-f)}}
 rec([],0,a,e);return {count,set}}
 let p=profiles(6,4,6),q=profiles(10,4,7),p2=byPairs(6,4,6),q2=byPairs(10,4,7);
 for(const [a,b] of [[p,p2],[q,q2]])assert(a.set.size===b.set.size&&[...a.set].every(x=>b.set.has(x)),"weighted profile agreement");
 assert(p.raw===1084&&q.raw===1817&&p.set.size===683&&q.set.size===1152);
 let min=60,example=null,comparisons=0;
 for(const a of p.set){let x=a.split(",").map(Number);for(const b of q.set){let y=b.split(",").map(Number),c=0;for(const u of x)for(const v of y)c+=u+v<L;comparisons++;if(c<min){min=c;example=[x,y]}}}
 // Independent count using histograms on the pair-generated profile sets.
 let audit=60;for(const a of p2.set){let x=Array(L+1).fill(0);for(const v of a.split(",").map(Number))x[v]++;for(const b of q2.set){let y=Array(L+1).fill(0);for(const v of b.split(",").map(Number))y[v]++;let c=0;for(let i=0;i<L;i++)for(let j=0;j<L-i;j++)c+=x[i]*y[j];audit=Math.min(audit,c)}}
 assert(min===31&&audit===min);
 // Sharpness placement. Coordinates (x,h,z,y) = (7,5,13,11).
 const u=[0,1,1,1],a=[0,0,0,1,1,2],b=[0,0,0,0,0,0,0,0,2,2];
 const E=[[0,0,0,2,0,1],[0,0,0,1,0,0],[0,0,0,1,0,0],[0,0,0,1,0,0]];
 const F=[[0,0,0,0,0,2,0,0,1,1],[0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0,0]];
 const cost=(x,h,y)=>u[h]+a[x]+b[y]+E[h][x]+F[h][y];
 const base=cart([Array.from({length:6},(_,i)=>i),Array.from({length:10},(_,i)=>i)]).map(([x,y])=>Math.min(...u.map((_,h)=>cost(x,h,y))));
 assert(base.filter(x=>x<T).length===31);
 // Choose five distinct good projection cells (three with cost 2, two with cost 0).
 const extra=[[1,6],[2,6],[3,6],[1,1],[2,1]];
 const group=new Map(),add=(s,c,n)=>{let k=s.join();if(!group.has(k))group.set(k,[]);for(let j=0;j<n;j++)group.get(k).push(c)};
 for(let h=0;h<H;h++)add([5],[h+1],u[h]);
 for(let x=0;x<6;x++)add([7],[x+1],a[x]);
 for(let y=0;y<10;y++)add([11],[y+1],b[y]);
 for(let h=0;h<H;h++){for(let x=0;x<6;x++)add([5,7],[h+1,x+1],E[h][x]);for(let y=0;y<10;y++)add([5,11],[h+1,y+1],F[h][y])}
 for(const c of extra)add([7,11],c,1);
 const cells=rows.map(([p,P,S])=>group.get(S.join())?.shift()||null);
 assert([...group.values()].every(x=>!x.length),"all placements used");
 const qs=[7,5,13,11],D=12*prod(qs),xs=cart(qs.map(q=>Array.from({length:q-1},(_,i)=>i+1))),reps=new Map();
 for(let v=1;v<D;v+=12)if(qs.every(q=>v%q))reps.set(qs.map(q=>v%q).join(),v);
 function fd(n,p){if(n===0)return [0n,1n];let [a,b]=fd(Math.floor(n/2),p),c=a*((2n*b-a+p)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d]}
 let rec=rows.map(([p,P,S])=>{for(let d=2;d*d<=p;d++)assert(p%d,"prime");let a=0,b=1,r=[];for(let i=0;i<P;i++){r.push(a);[a,b]=[b,(a+b)%p];if(i+1<P)assert(a!==0||b!==1,"first period")}assert(a===0&&b===1&&D%P===0,"period");assert(qs.filter(q=>P%q===0).sort().join()===S.slice().sort().join(),"support");return r});
 let checks=0,parities=[];
 for(const m of [2,6]){let maps=rows.map(()=>new Map()),res=rows.map(([p,P,S],i)=>{if(!cells[i])return 0;const x=qs.map(q=>S.includes(q)?cells[i][S.indexOf(q)]:1);return rec[i][m*reps.get(x.join())%P]});
 let basemin=Array(60).fill(99),fullmin=Array(60).fill(99),extraHit=Array(60).fill(0);
 for(const x of xs){let v=reps.get(x.join()),j=(x[0]-1)*10+x[3]-1,nb=0,ne=0;for(let i=0;i<rows.length;i++){const [p,P,S]=rows[i],f=rec[i][m*v%P],k=S.map(q=>x[qs.indexOf(q)]).join();assert(f!==0&&f===Number(fd(m*v,BigInt(p))[0]),"fib");let map=maps[i];if(map.has(k))assert(map.get(k)===f,"support");else map.set(k,f);let hit=f===res[i];assert(hit===!!(cells[i]&&k===cells[i].join()),"hit");if(hit){if(i<35)nb++;else ne++}checks++}basemin[j]=Math.min(basemin[j],nb);fullmin[j]=Math.min(fullmin[j],nb+ne);extraHit[j]=ne}
 for(let i=0;i<rows.length;i++)assert(maps[i].size===prod(rows[i][2].map(q=>q-1))&&new Set(maps[i].values()).size===maps[i].size,"injectivity");
 assert(basemin.join()===base.join()&&basemin.filter(v=>v<T).length===31&&basemin.filter((v,j)=>v<T&&!extraHit[j]).length===26);
 parities.push({m,base_good:31,uncharged_good:26,total_good:fullmin.filter(v=>v<T).length,residues:res,basemin,fullmin,extraHit});
 }
 return {H,T,U,L,profiles:[{raw:p.raw,truncated:p.set.size,allocation_multisets:p2.count},{raw:q.raw,truncated:q.set.size,allocation_multisets:q2.count}],comparisons_per_method:comparisons,minimum:min,audit_minimum:audit,example,sharpness:{u,a,b,E,F,extra,cells},primes:rows,period_checks:rows.length,predicate_checks:checks,parities};
}
const rows=[[5,20,[5]],[11,10,[5]],[31,30,[5]],[13,28,[7]],[29,14,[7]],[211,42,[7]],[421,84,[7]],[79,78,[13]],[233,52,[13]],[521,26,[13]],[859,78,[13]],[135721,156,[13]],[71,70,[5,7]],[911,70,[5,7]],[141961,140,[5,7]],[21211,210,[5,7]],[767131,210,[5,7]],[8288823481,420,[5,7]],[131,130,[5,13]],[1951,390,[5,13]],[2081,130,[5,13]],[2731,390,[5,13]],[24571,130,[5,13]],[866581,390,[5,13]],[89,44,[11]],[199,22,[11]],[19801,132,[11]],[9901,66,[11]],[661,220,[5,11]],[474541,220,[5,11]],[331,110,[5,11]],[39161,110,[5,11]],[86461,660,[5,11]],[900241,660,[5,11]],[518101,660,[5,11]],[4621,462,[7,11]],[229769,154,[7,11]],[988681,308,[7,11]],[9321929,154,[7,11]],[19630381,462,[7,11]]];
console.log(JSON.stringify(verify(rows),null,2));
