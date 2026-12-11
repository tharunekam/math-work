// W39 generation 57. Run: node verify.js
function verify(){
 const assert=(x,m)=>{if(!x)throw Error(m||"assert")},prod=a=>a.reduce((a,b)=>a*b,1);
 function cart(ds){let a=[[]];for(const d of ds)a=a.flatMap(x=>d.map(y=>[...x,y]));return a}
 const comb=(n,k)=>{if(k<0||n<k)return 0;let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return a};
 const lo=(g,a,k)=>k*Math.floor(g/a)+Math.max(0,k-a+g%a);
 function bounds(A,B,k,l){let d=0,e=0;for(let g=0;g<=A*B;g++){if(lo(g,A,k)>=B-l+1&&lo(g,B,l)>=A-k+1){d=g;break}}
 for(let g=0;g<=A*B;g++){let m=A*B-g,q=Math.floor(m/B),r=m%B,p=Math.floor(m/A),s=m%A;if((B-r)*comb(q,k)+r*comb(q+1,k)<=(l-1)*comb(A,k)&&(A-s)*comb(p,l)+s*comb(p+1,l)<=(k-1)*comb(B,l)){e=g;break}}return [Math.ceil(A*B/(k*l)),e,d]}
 const pop=x=>{let r=0;for(;x;x&=x-1)r++;return r};
 let cases=0,implications=0;
 for(const [A,B] of [[3,4],[3,5],[4,4]]){const bs=cart([Array.from({length:A},(_,i)=>i+1),Array.from({length:B},(_,i)=>i+1)]).map(([k,l])=>[k,l,Math.max(...bounds(A,B,k,l))]);for(let g=0;g<2**(A*B);g++){cases++;let rows=Array.from({length:A},(_,i)=>(g>>(i*B))&((1<<B)-1)),min=Array(A+1).fill(B+1);for(let s=1;s<(1<<A);s++){let u=0;for(let i=0;i<A;i++)if(s&(1<<i))u|=rows[i];min[pop(s)]=Math.min(min[pop(s)],pop(u))}for(const [k,l,b] of bs)if(min[k]>=B-l+1){assert(pop(g)>=b,"small projection");implications++}}}
 function scalar(ds,T){const a=[4,3,5,4],b=[6,6,7],edges=[[0,1],[1,2],[1,3]];
 function node(v,p){let D=ds[v],M=Math.min(a[v],D*T);for(let i=0;i<edges.length;i++){let [x,y]=edges[i];let w=x===v?y:y===v?x:-1;if(w<0||w===p)continue;let m=node(w,v),d=ds[w],q=Math.floor(m/d),r=m%d;const phi=t=>(d-r)*Math.max(0,t-q)+r*Math.max(0,t-q-1);let j=0;while(j<T&&D*phi(j+1)<=b[i])j++;M+=D*j+(j<T?Math.min(D-1,Math.floor((b[i]-D*phi(j))/(phi(j+1)-phi(j)))):0)}return Math.min(D*T,M)}
 return node(0,-1)}
 let table=[],valid=[];for(let k=1;k<=6;k++){let row=[];for(let l=1;l<=10;l++){let m=scalar([k,4,12,l],3);row.push(m);if(m<k*3)valid.push([k,l,...bounds(6,10,k,l)])}table.push(row)}
 assert(valid.length===21&&JSON.stringify(table)===JSON.stringify([[3,3,3,3,3,3,3,3,3,3],[6,6,6,6,6,6,6,6,6,6],[9,9,9,9,9,9,9,8,8,8],[12,12,12,12,12,11,10,9,9,9],[15,15,15,15,14,12,11,10,10,10],[18,18,18,17,16,13,12,11,11,11]]),"scalar");
 const best=[2,3,4].map(i=>Math.max(...valid.map(v=>v[i])));assert(best.join()==="3,8,9");
 const witness=[1,2,4,8+16,32+64,128+256];let rects=0;for(const [k,l] of valid)for(let a=1;a<64;a++)if(pop(a)===k)for(let b=1;b<1024;b++)if(pop(b)===l){let u=0;for(let i=0;i<6;i++)if(a&(1<<i))u|=witness[i];assert(u&b,"9-cell example");rects++}
 const rows=[[5,20,[5],[1]],[11,10,[5],[2]],[31,30,[5],[3]],[13,28,[7],[1]],[29,14,[7],[1]],[211,42,[7],[2]],[421,84,[7],[2]],...[[79,78],[233,52],[521,26],[859,78],[135721,156]].map(([p,P])=>[p,P,[13],null]),...[[71,70],[911,70],[141961,140],[21211,210],[767131,210],[8288823481,420]].map(([p,P])=>[p,P,[5,7],null]),...[[131,130],[1951,390],[2081,130],[2731,390],[24571,130],[866581,390]].map(([p,P])=>[p,P,[5,13],null]),...[[89,44],[199,22],[19801,132],[9901,66]].map(([p,P],i)=>[p,P,[11],[i+1]]),...[[661,220],[474541,220],[331,110],[39161,110],[86461,660],[900241,660],[518101,660]].map(([p,P],i)=>[p,P,[5,11],i<6?[4,i+5]:null]),...[[4621,462],[229769,154],[988681,308],[9321929,154],[19630381,462]].map(([p,P],i)=>[p,P,[7,11],[[3,1],[3,2],[4,3],[5,4],[6,5]][i]])];
 const qs=[7,5,13,11],D=12*prod(qs),xs=cart(qs.map(q=>Array.from({length:q-1},(_,i)=>i+1))),reps=new Map();for(let u=1;u<D;u+=12)if(qs.every(q=>u%q))reps.set(qs.map(q=>u%q).join(),u);
 assert(xs.length===2880&&reps.size===xs.length&&rows.length===40&&new Set(rows.map(r=>r[0])).size===40);
 function fd(n,p){if(n===0)return [0n,1n];const [a,b]=fd(Math.floor(n/2),p),c=a*((2n*b-a+p)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d]}
 let checks=0,parities=[];
 const rec=rows.map(([p,P,S,cell])=>{for(let d=2;d*d<=p;d++)assert(p%d,"prime");let a=0,b=1,r=[];for(let i=0;i<P;i++){r.push(a);[a,b]=[b,(a+b)%p];if(i+1<P)assert(a!==0||b!==1,"period")}assert(a===0&&b===1,"period end");assert(D%P===0&&qs.filter(q=>P%q===0).sort().join()===S.slice().sort().join(),"support");return r});
 for(const m of [2,6]){let maps=rows.map(()=>new Map()),res=rows.map(([p,P,S,cell],i)=>{if(!cell)return 0;let x=qs.map(q=>S.includes(q)?cell[S.indexOf(q)]:1);return rec[i][(m*reps.get(x.join()))%P]});let basemin=Array(60).fill(99),totmin=Array(60).fill(99),extra=Array(60).fill(0);
 for(const x of xs){const u=reps.get(x.join()),j=(x[0]-1)*10+x[3]-1;let b=0,e=0;for(let i=0;i<rows.length;i++){const [p,P,S,cell]=rows[i],v=rec[i][m*u%P],k=S.map(q=>x[qs.indexOf(q)]).join();assert(v!==0&&v===Number(fd(m*u,BigInt(p))[0]),"fib");let map=maps[i];if(map.has(k))assert(map.get(k)===v,"support independence");else map.set(k,v);const hit=v===res[i];assert(hit===!!(cell&&k===cell.join()),"hit");if(hit){if(i<35)b++;else e++}checks++}basemin[j]=Math.min(basemin[j],b);totmin[j]=Math.min(totmin[j],b+e);extra[j]=e}
 for(let i=0;i<rows.length;i++)assert(maps[i].size===prod(rows[i][2].map(q=>q-1))&&new Set(maps[i].values()).size===maps[i].size,"injectivity");
 let good=basemin.filter(v=>v<=2).length,survive=basemin.filter((v,j)=>v<=2&&extra[j]===0).length;assert(good>=9&&survive>=4);parities.push({m,base_good:good,uncharged_good:survive,total_good:totmin.filter(v=>v<=2).length,base_min:basemin,total_min:totmin,extra_hit:extra,residues:res})}
 return {abstract_masks:cases,abstract_implications:implications,table,valid_rectangles:valid,best_bounds:best,sharp_9_cell_rows:witness,sharp_example_rectangles_checked:rects,primes:rows,period_checks:rows.length,fibonacci_predicate_checks:checks,parities}
}
console.log(JSON.stringify(verify(),null,2));
