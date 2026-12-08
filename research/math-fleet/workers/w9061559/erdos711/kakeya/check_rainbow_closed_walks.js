function run(){
let graphs=0,splitEdges=0,projectionChecks=0,walks=0,degenerateChecks=0,decompositionChecks=0,repeatProjection=0,arithmeticFamilies=0,parallelEdges=0,gapChecks=0,positiveEight=0;
function adj(n,edges){let a=Array.from({length:n},()=>[]);edges.forEach(([u,v,c],i)=>{a[u].push([v,c,i]);a[v].push([u,c,i])});return a}
function split(n,e,D){
 let a=adj(n,e),at=Array.from({length:n},()=>new Map()),orig=[];
 for(let u=0;u<n;u++){let q=Math.max(1,Math.ceil(a[u].length/D));for(let j=0;j<q;j++)orig.push(u);let start=orig.length-q;a[u].forEach((z,i)=>at[u].set(z[2],start+Math.floor(i/D)))}
 let ee=e.map(([u,v,c],i)=>[at[u].get(i),at[v].get(i),c]);return [orig,ee]
}
function stats(n,e,l,collect=false){
 let a=adj(n,e),T=0,B=0,U=0,R=0,sim=0,seqs=[];
 for(let u=0;u<n;u++){
  let path=[u],colors=[],ids=[];
  function go(v){
   if(ids.length===l){if(v!==u)return;T++;let simple=new Set(path.slice(0,-1)).size===l,rainbow=new Set(colors).size===l;if(path[2]===u)U++;if(!simple||!rainbow)B++;if(rainbow){R++;if(simple)sim++;if(collect&&simple)seqs.push([path.slice(),ids.slice()])}return}
   for(let [w,c,i] of a[v]){if(ids.length===l-1&&w!==u)continue;path.push(w);colors.push(c);ids.push(i);go(w);path.pop();colors.pop();ids.pop()}
  }go(u)
 }
 return {T,B,U,R,sim,seqs}
}
function audit(n,e,lengths){
 let a=adj(n,e);for(let v of a)if(new Set(v.map(x=>x[1])).size!==v.length)throw Error("proper");
 const D=Math.max(1,Math.ceil(2*e.length/n)),[orig,ee]=split(n,e,D);
 if(orig.length>2*n||adj(orig.length,ee).some(v=>v.length>D))throw Error("degree");
 ee.forEach(([u,v,c],i)=>{if(orig[u]!==e[i][0]||orig[v]!==e[i][1]||c!==e[i][2])throw Error("edge");splitEdges++});
 for(let l of lengths){
  let r=l/2,h=stats(orig.length,ee,l,true),o=stats(n,e,l),S=adj(orig.length,ee).reduce((z,v)=>z+BigInt(v.length)**BigInt(r),0n);
  if(BigInt(h.U)**BigInt(r)>BigInt(h.T)**BigInt(r-1)*S||h.B>4*r*r*h.U)throw Error("lemma");
  if(BigInt(h.T)*BigInt(orig.length)**BigInt(l)<BigInt(2*e.length)**BigInt(l))throw Error("trace");
  if(h.T-h.B>o.R)throw Error("projection count");
  let seen=new Set();for(let [p,ids] of h.seqs){let q=p.map(v=>orig[v]),key=q[0]+":"+ids.join(",");if(seen.has(key))throw Error("duplicate");seen.add(key);projectionChecks++;if(new Set(q.slice(0,-1)).size<l)repeatProjection++}
  walks+=h.T;degenerateChecks++;
 }
 if(lengths.includes(8)){
  let x=stats(n,e,3),y=stats(n,e,4),z=stats(n,e,5),w=stats(n,e,8);
  if(w.R>w.sim+8*(2*x.sim*z.sim+y.sim*y.sim))throw Error("decomposition");
  decompositionChecks++;if(w.R)positiveEight++;
 }
 graphs++;
}
for(let n=2;n<=5;n++){let all=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)all.push([u,v,u^v]);
 for(let mask=0;mask<2**all.length;mask++){let e=all.filter((_,i)=>mask>>i&1);audit(n,e,[4,6])}}
let seed=7112026;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
for(let j=0;j<90;j++){let n=6+rnd(4),e=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(rnd(5)<2)e.push([u,v,j%2?u^v:e.length]);audit(n,e,[4,6,8])}
// A center split into two clones can create a simple lifted cycle projecting to a repeated vertex.
audit(5,[[0,1,0],[0,3,1],[0,2,2],[0,4,3],[1,2,4],[3,4,5]],[4,6,8]);
// Direct repeated-site control with degree cap 2, independently of average-degree choice.
{let e=[[0,1,0],[0,3,1],[0,2,2],[0,4,3],[1,2,4],[3,4,5]], [orig,ee]=split(5,e,2),h=stats(orig.length,ee,6,true);if(!h.seqs.some(([p])=>new Set(p.slice(0,-1).map(v=>orig[v])).size<6))throw Error("repeat control");}
for(let j=0;j<180;j++){
 let k=8+rnd(5),ds=j%2?[13,17,19,23,29]:[2,3,4,5,6],offsets=ds.map(()=>rnd(25)-12),rows=ds.map((d,i)=>Array.from({length:k},(_,t)=>offsets[i]+d*t)),sites=[...new Set(rows.flat())],ix=new Map(sites.map((v,i)=>[v,i])),G=[];
 for(let t=Math.ceil(k/4);t<=Math.floor(k/2);t++)G.push(t);
 let full=[];rows.forEach((row,d)=>G.forEach(t=>{for(let i=0;i<t;i++)full.push([ix.get(row[i]),ix.get(row[i+t]),d,t])}));
 for(let rep=0;rep<12;rep++){let ts=ds.map(()=>G[rnd(G.length)]),raw=full.filter(e=>e[3]===ts[e[2]]),seen=new Set(),e=[];for(let [u,v,c] of raw){let key=Math.min(u,v)+":"+Math.max(u,v);if(seen.has(key)){parallelEdges++;if(j%2)throw Error("prime parallel");continue}seen.add(key);e.push([u,v,c])}
 let a=adj(sites.length,e);if(a.some(v=>new Set(v.map(x=>x[1])).size!==v.length))throw Error("gap proper");if(raw.length*4<ds.length*k)throw Error("gap count");gapChecks++;
 }
 arithmeticFamilies++;
}
return {graphs,splitEdges,projectionChecks,walks,degenerateChecks,decompositionChecks,repeatProjection,arithmeticFamilies,parallelEdges,gapChecks,positiveEight,failures:0};
}

console.log(JSON.stringify(run(),null,2));
