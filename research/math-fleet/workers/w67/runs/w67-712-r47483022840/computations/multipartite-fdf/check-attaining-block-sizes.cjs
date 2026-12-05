/* Eight exact part-size profiles on 3Q-t vertices, Q>=3.
Node 20+, no dependencies. Compute actual arc and hyperedge sets to
validate the single distinguished vertex construction at each trial. */
function choose3(n){return n*(n-1)*(n-2)/6;}
function shapes(q){return [
 [0,[q,q,q],false],[0,[q+1,q,q-1],true],
 [1,[q,q,q-1],false],[1,[q+1,q-1,q-1],true],[1,[q+1,q,q-2],true],
 [2,[q,q-1,q-1],false],[2,[q,q,q-2],true],[2,[q+1,q-1,q-2],true]];}
function verify(q,t,bs,flip){
 const c=bs.flatMap((a,k)=>Array(a).fill(k)), n=c.length;
 const r=(i,j)=>c[i]!==c[j] && (flip&&(i===0||j===0)? (c[j]+1)%3===c[i]:(c[i]+1)%3===c[j]);
 const deg=c.map((_,i)=>c.reduce((s,_,j)=>s+Number(r(i,j)),0));
 const pre=bs.map((a,k)=>c.map((b,i)=>[b,i]).filter(z=>z[0]===k).map(z=>z[1]));
 for(let X=0;X<3;X++)for(let Y=X+1;Y<3;Y++){
  // The two sides' neighbor sets must be nested in a square-free bipartite tournament.
  const ordered=pre[X].map(i=>new Set(pre[Y].filter(j=>r(i,j)))).sort((a,b)=>a.size-b.size);
  for(let k=1;k<ordered.length;k++)if([...ordered[k-1]].some(j=>!ordered[k].has(j)))throw Error('alternating square');
 }
 let e=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)
   if(!(c[i]===c[j]&&c[j]===c[k])&&!(r(i,j)&&r(i,k))&&!(r(j,i)&&r(j,k))&&!(r(k,i)&&r(k,j)))e++;
 const raw=n**3-3*q*n*n+(5*q*q-3*q)*n-t*(q*q-1);
 const cost=deg.reduce((a,d)=>a+(d-q)*(d-q+1),0);
 if(raw!==6*e||e>choose3(n))throw Error('incorrect count');
 const ds=c.map((b,i)=>flip?(b===0?(i===0?bs[2]:bs[1]):b===1?bs[2]+1:bs[0]-1):bs[(b+1)%3]);
 if(ds.some((d,i)=>d!==deg[i]))throw Error('degree mismatch');
 return {q,t,partition:bs,distinguished:flip,edges:e,integerDegreeCost:cost};
}
const rows=[];for(let q=3;q<=25;q++)for(let [t,b,f] of shapes(q))rows.push(verify(q,t,b,f));
console.log(JSON.stringify(rows,null,2));
