// Run: node check_short_relation_packing.js
// This checks the finite modular extraction, not the unrestricted conjecture.
console.log(JSON.stringify((function audit(){
const mod=(x,p)=>((x%p)+p)%p;
let out={configurations:0,packingChecks:0,cycles:0,coefficients:0,integerLifts:0,failures:0};
function check(ok,msg){if(!ok)throw Error(msg)}
function pack(D,rows,p){
 const m=D.length, S=[...new Set(rows.flat())],s=S.length,k=rows[0].length;
 const a=Math.floor(k/2), c=Math.floor(k*m/(4*s));
 check(a>=2&&c>=2,"degree assumptions");
 let t=1,paths=a*(c-1);while(paths<=m){t++;paths*=(a-1)*(c-1);check(t<100,"threshold")}
 const r=2*t; let active=new Set(D.map((_,i)=>i)), removed=0, cycles=[];
 const siteIndex=new Map(S.map((v,i)=>[v,m+i]));
 while(2*active.size>=m){
  const adj=Array.from({length:m+s},()=>new Set());
  for(const i of active)for(const v of rows[i]){let j=siteIndex.get(v);adj[i].add(j);adj[j].add(i)}
  let queue=[];for(let i=0;i<adj.length;i++)if(adj[i].size<(i<m?a:c))queue.push(i);
  for(let z=0;z<queue.length;z++){let i=queue[z];if(adj[i].size===0)continue;for(const j of adj[i]){adj[j].delete(i);if(adj[j].size===(j<m?a:c)-1)queue.push(j)}adj[i].clear()}
  check(adj.some(x=>x.size),"empty core");
  check(adj.every((v,i)=>!v.size||v.size>=(i<m?a:c)),"core degree");
  let cyc=null;
  for(let root=0;root<m&&!cyc;root++)if(adj[root].size){
   let par=new Map([[root,-1]]), q=[root];
   for(let z=0;z<q.length&&!cyc;z++){let u=q[z];for(const v of adj[u]){
    if(!par.has(v)){par.set(v,u);q.push(v);continue}
    if(par.get(u)===v||par.get(v)===u)continue;
    let U=[],V=[],x=u,y=v;while(x!==-1){U.push(x);x=par.get(x)}while(y!==-1){V.push(y);y=par.get(y)}
    let h=U.findIndex(v=>V.includes(v)),j=V.indexOf(U[h]);let candidate=U.slice(0,h+1).concat(V.slice(0,j).reverse());
    if(candidate.length<=2*r){cyc=candidate;break}
   }}
  }
  check(cyc&&cyc.length>=4&&cyc.length%2===0&&new Set(cyc).size===cyc.length,"short simple cycle");
  let coeff=[],sum=0;
  for(let j=0;j<cyc.length;j++){let i=cyc[j];if(i>=m)continue;
   let prev=S[cyc[(j+cyc.length-1)%cyc.length]-m],next=S[cyc[(j+1)%cyc.length]-m];
   let h=rows[i].indexOf(next)-rows[i].indexOf(prev);
   check(h!==0&&Math.abs(h)<k&&active.has(i),"bad coefficient");
   sum+=h*D[i];coeff.push([i,h]);
  }
  check(p?mod(sum,p)===0:sum===0,"relation");
  check(coeff.length<=r,"support bound");
  if(p&&p>r*(k-1)*Math.max(...D)){check(sum===0,"integer lift");out.integerLifts++}
  for(const [i] of coeff){active.delete(i);removed++}
  cycles.push(coeff);out.cycles++;out.coefficients+=coeff.length;
 }
 check(removed>m/2&&cycles.length>=Math.ceil(m/(2*r)),"packing count");
 out.packingChecks++;
 return {r,cycles:cycles.length};
}
for(const p of [29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]){
 const D=Array.from({length:p-1},(_,i)=>i+1);
 for(let k=9;k<=Math.floor((p-1)/3);k+=3)for(let seed=0;seed<8;seed++){
  let forbidden=new Set([seed%p,(7*seed+1)%p]); if(forbidden.size<2)forbidden.add((seed+2)%p);
  let rows=D.map(d=>{for(let j=0;j<p;j++){let x=mod(j+seed*d*d,p), row=Array.from({length:k},(_,i)=>mod(x+i*d,p));if(row.every(v=>!forbidden.has(v)))return row}throw Error("no row")});
  check(new Set(rows.flat()).size<D.length,"not deficient");
  pack(D,rows,p);out.configurations++;
 }
}
return out;
})(), null, 2));
