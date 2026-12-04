'use strict';
function research(C,budget){
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){let r=a%b;a=b;b=r}return a};
 const frac=(a,b)=>{if(b<0){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]};
 const add=(a,b)=>frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 const neg=a=>[-a[0],a[1]], key=a=>a.join("/");
 const sortEdges=es=>es.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
 const choice=[];for(let l=2;l<=12;l+=2)for(let e of [-1,1])for(let t of [-1,1])choice.push([l,e,t]);
 const valid=es=>{let out=new Map(),inn=new Set();for(const [a,b] of es){if(a===b||out.has(a)||inn.has(b))return false;out.set(a,b);inn.add(b)}for(const a of out.keys()){let p=a,s=new Set();while(out.has(p)){if(s.has(p))return false;s.add(p);p=out.get(p)}}return true};
 const templates=new Map(), shapes={path1:[[0,1]],path2:[[0,1],[1,2]],path3:[[0,1],[1,2],[2,3]],path4:[[0,1],[1,2],[2,3],[3,4]],fork4:[[0,1],[0,2],[0,3],[3,4]],star4:[[0,1],[0,2],[0,3],[0,4]],cycle3:[[0,1],[1,2],[2,0]],cycle4:[[0,1],[1,2],[2,3],[3,0]]};
 let stats={};
 for(const [name,shape] of Object.entries(shapes)){
   const seen=new Set();let evaluated=0;let p=[0],es=[],charges=[[]];
   function finish(){
     evaluated++;
     let edges=es.map(e=>e.slice());
     for(let i=0;i<p.length;i++){
       let terms=charges[i].slice(),w=terms.reduce(add,[0,1]);
       if(w[0]){
         if(Math.abs(w[0])!==1||w[1]%2)return;
         let d=-w[1]/w[0];edges.push([p[i]-d/2,p[i]+d/2]);terms.push(frac(1,d));
       }
       for(let m=1;m<(1<<terms.length)-1;m++){let v=[0,1];for(let j=0;j<terms.length;j++)if(m>>j&1)v=add(v,terms[j]);if(!v[0])return}
     }
     let high=[];for(let i=0;i<es.length;i++){let s=es[i][2];high.push(s===1?es[i][0]:es[i][1])}for(let i=es.length;i<edges.length;i++)high.push(edges[i][0],edges[i][1]);
     let mn=Math.min(...high),mx=Math.max(...high);if(mx-mn>72)return;
     edges=edges.map((e,i)=>i<es.length?(e[2]===1?[e[0]-mn,e[1]]:[e[0],e[1]-mn]):[e[0]-mn,e[1]-mn]);
     if(!valid(edges))return;
     sortEdges(edges);let k=JSON.stringify(edges);seen.add(k);let prev=templates.get(k);
     if(!prev)templates.set(k,{edges,shapes:[name]});else if(!prev.shapes.includes(name))prev.shapes.push(name);
   }
   function rec(i){
     if(i===shape.length){finish();return}
     let [a,b]=shape[i],old=b<p.length;
     for(let [l,e,t] of choice){
       let q=p[a]+2*e*l;
       if(old?q!==p[b]:p.includes(q))continue;
       if(!old){p.push(q);charges.push([])}
       charges[a].push(frac(-t,l));charges[b].push(frac(t,l));
       let u=(p[a]+p[b])/2,s=e*t;es.push(s===1?[u,-l,1]:[-l,u,-1]);
       rec(i+1);es.pop();charges[a].pop();charges[b].pop();if(!old){p.pop();charges.pop()}
     }
   }
   rec(0);stats[name]={evaluated,unique:seen.size};
 }
 // Odd-label one-long tiles: both integer poles use two HH corrections.
 const oddTiles=new Set(),oddStats={};
 for(let l=3;l<=25;l+=2){
   let ps=new Map();
   for(let x=1;x<=l*l;x++)if(l*l%x===0)for(let s of [-1,1]){
     let a=l+s*x,b=l+s*(l*l/x);
     if(!a||!b||a===b||a%2||b%2)continue;
     if(a*b!==l*(a+b))throw Error("odd divisor equation");
     let pair=[a,b].sort((a,b)=>a-b);ps.set(pair.join(","),pair);
   }
   let accepted=new Set();
   for(let ds of ps.values())for(let dt of ps.values())for(let s of [-1,1]){
     let hh=[...ds.map(d=>[-l-d/2,-l+d/2]),...dt.map(d=>[l+d/2,l-d/2])];
     let mn=Math.min(0,...hh.flat()),es=hh.map(([a,b])=>[a-mn,b-mn]);
     es.push([-mn,-l]);if(s===-1)es=es.map(([a,b])=>[b,a]);
     if(!valid(es)||Math.max(...es.flat().filter(x=>x>=0))>72)continue;
     let k=JSON.stringify(sortEdges(es));accepted.add(k);oddTiles.add(k);
     templates.set(k,{edges:es,shapes:["oddBridge"]});
   }
   oddStats[l]={correctionPairs:ps.size,accepted:accepted.size};
 }
 stats.oddBridge={unique:oddTiles.size,labels:oddStats};
 for(const row of [[[-4,6],[-2,10],[4,0],[7,9],[9,-1],[11,13],[12,8],[13,7],[14,-4],[16,4],[20,16]],[[-4,6],[3,5],[4,0],[6,-2],[7,9],[9,-1],[12,8],[13,7],[14,-4],[16,4],[20,16]],[[-4,14],[-2,10],[0,4],[4,16],[6,-4],[7,13],[8,12],[9,7],[11,-1],[13,11],[16,20]],[[-4,14],[0,4],[4,16],[6,-4],[7,13],[8,12],[11,-1],[13,11],[14,-2],[16,20],[17,15]],[[-4,6],[-2,10],[3,5],[4,0],[6,-2],[9,-1],[11,13],[12,8],[13,7],[14,-4],[16,4],[20,16]],[[-4,10],[0,12],[1,3],[3,9],[4,-2],[7,-1],[8,20],[9,7],[10,6],[11,17],[12,-4],[18,14]],[[-4,10],[2,6],[8,-4],[9,3],[10,14],[11,13],[12,0],[13,-1],[16,-2],[17,11],[19,17],[20,8]],[[-4,14],[-2,10],[0,4],[4,16],[6,-4],[7,13],[8,12],[9,7],[11,-1],[14,-2],[16,20],[17,15]],[[-4,6],[-2,10],[4,0],[7,9],[9,-1],[11,13],[12,8],[13,7],[14,-4],[16,4],[21,15],[24,12]],[[-4,6],[3,5],[4,0],[6,-2],[7,9],[9,-1],[12,8],[13,7],[14,-4],[16,4],[21,15],[24,12]],[[-4,10],[-2,14],[9,3],[11,13],[12,0],[13,-1],[15,17],[16,12],[17,11],[18,-4],[20,8],[24,20]],[[-4,10],[7,9],[9,3],[10,-2],[11,13],[12,0],[13,-1],[16,12],[17,11],[18,-4],[20,8],[24,20]],[[-4,14],[-2,10],[0,4],[4,16],[6,-4],[7,13],[8,12],[9,7],[11,-1],[12,24],[13,11],[15,21]],[[-4,14],[0,4],[4,16],[6,-4],[7,13],[8,12],[11,-1],[12,24],[13,11],[14,-2],[15,21],[17,15]],[[-4,18],[-2,14],[0,12],[3,9],[8,20],[10,-4],[11,17],[12,16],[13,11],[15,-1],[17,15],[20,24]],[[-4,18],[0,12],[3,9],[8,20],[10,-4],[11,17],[12,16],[15,-1],[17,15],[18,-2],[20,24],[21,19]],[[-6,9],[3,7],[6,0],[9,-4],[11,15],[12,14],[14,-1],[17,-2],[18,12],[19,11],[20,18],[27,3]],[[-6,18],[0,24],[7,9],[8,16],[9,15],[10,-2],[13,-1],[15,13],[16,12],[18,-4],[21,27],[24,20]],[[0,4],[6,-4],[8,12],[9,11],[11,-1],[14,-2],[15,9],[16,8],[17,15],[18,-6],[24,0],[27,21]],[[0,6],[3,27],[9,-6],[10,12],[11,19],[12,18],[13,-2],[16,-1],[18,16],[19,15],[21,-4],[27,23]],[[0,4],[4,16],[5,7],[6,-4],[7,13],[8,-2],[11,-1],[13,11],[14,10],[16,8],[20,-8],[32,24]],[[0,4],[6,-4],[8,12],[9,11],[11,-1],[14,-2],[15,9],[16,8],[17,15],[18,6],[20,-8],[32,24]],[[0,8],[12,-8],[14,26],[15,17],[16,24],[17,23],[18,-2],[21,-1],[23,21],[24,20],[26,-4],[32,28]],[[0,8],[12,-8],[16,24],[18,22],[19,21],[21,-1],[24,-2],[25,19],[26,-4],[27,25],[28,16],[32,28]]])for(const orient of [1,-1]){let es=sortEdges(row.map(([a,b])=>orient===1?[a,b]:[b,a]));if(!valid(es))throw Error("bad compact label-one tile");templates.set(JSON.stringify(es),{edges:es,shapes:["oddBridge"]});}
 const fresh=[...templates.values()].filter(x=>x.shapes.some(n=>/fork|star|cycle/.test(n))&&!x.shapes.some(n=>/^path/.test(n)));
 // Separate exact arithmetic replay, not an independent reasoning agent.
 const bgcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){let r=a%b;a=b;b=r}return a};
 const bf=(a,b)=>{if(b<0n){a=-a;b=-b}let g=bgcd(a,b);return [a/g,b/g]};
 const ba=(a,b)=>bf(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 // Prior exact replay is preserved in the previous immutable checkpoint, not repeated here.
 const Q=[[10,-2],[-3,11],[-10,18],[25,-17],[7,5],[4,8],[3,9],[0,12]], mod=(x,n)=>((x%n)+n)%n;
 function pack(C,budget,perAnchor=budget){
   const slots=[];for(const e of Q)for(let k=0;k<2;k++)for(let u=C-e[k]-8;u>=0;u-=8)slots.push([u,k]);
   const ix=new Map(slots.map((s,i)=>[s.join(","),i])),h=slots.length,roof=Math.max(...slots.map(x=>x[0])),limit=roof+8*42+1;
   let all=[],uniq=new Set(),counts={hh:0,old:0,new:0,splitHH:0,splitMixed:0,splitOdd:0,odd:0,ends:0};
   const loidx=(v,k)=>h+(-v-1)*2+k;
   let splitChecks=0, splitExamples=[];
   function put(es,typ,ends=[]){
     if(!valid(es))return;
     const ids=[];for(const [a,b] of es){if(a<0&&b<0)return;for(let [v,k]of [[a,0],[b,1]]){let j=v<0?loidx(v,k):ix.get([v,k].join(","));if(j===undefined)return;ids.push(j)}}
     for(let [u,k]of ends){let j=ix.get([u,k].join(","));if(j===undefined)return;ids.push(j,h+50+k,h+52+u)}
     if(new Set(ids).size!==ids.length)return;
     let k=JSON.stringify([sortEdges(es),ends]);if(uniq.has(k))return;uniq.add(k);
     if(typ.startsWith("split")||typ==="odd"){
       let sums=new Map();for(let [a,b] of es){let ts=a>=0&&b>=0?[[a+b,bf(1n,BigInt(b-a))]]:a>=0?[[2*(a-b),bf(1n,BigInt(-b))],[2*(a+b),bf(-1n,BigInt(-b))]]:[[2*(b-a),bf(-1n,BigInt(-a))],[2*(b+a),bf(1n,BigInt(-a))]];for(let [p,v] of ts)sums.set(p,ba(sums.get(p)||[0n,1n],v))}
       if([...sums.values()].some(v=>v[0]!==0n))throw Error("split row not neutral");
       if(typ.startsWith("split"))splitChecks++;if(splitExamples.length<5)splitExamples.push({es:es.map(e=>e.slice()),typ});
     }
     all.push({es,ids,typ,ends});counts[typ]++;
   }
   let by=new Map();for(const [a,k] of slots)if(k===0)for(const [b,j] of slots)if(j===1&&a!==b){let p=a+b;if(!by.has(p))by.set(p,[]);by.get(p).push([a,b])}
   const splits=new Map();let oddTriples=0;
   for(const [p,es] of by){for(let i=0;i<es.length;i++)for(let j=i+1;j<es.length;j++){
     let d1=es[i][1]-es[i][0],d2=es[j][1]-es[j][0],v=add(frac(1,d1),frac(1,d2));
     if(Math.abs(v[0])!==1)continue;
     let d=v[1]/v[0];if((p-d)%2!==0)continue;
     let a=(p-d)/2,b=(p+d)/2;if(a<0||b<0||a>roof||b>roof)continue;
     if((d1-d)*(d2-d)!==d*d)throw Error("factorization mismatch");
     let k=a+","+b;if(!splits.has(k))splits.set(k,[]);splits.get(k).push([es[i],es[j]]);
   }}
   // Same-pole two-edge splits are impossible when d is odd.  Enumerate
   // genuine three-edge replacements at odd poles by exact rational matching.
   for(const [p,es] of by){if(p%2===0)continue;
     for(let i=0;i<es.length;i++)for(let j=i+1;j<es.length;j++)for(let k=j+1;k<es.length;k++){
       let trip=[es[i],es[j],es[k]];if(!valid(trip))continue;
       let v=trip.map(([a,b])=>frac(1,b-a)).reduce(add,[0,1]);
       if(Math.abs(v[0])!==1)continue;let d=v[1]/v[0];
       if((p-d)%2!==0)continue;let a=(p-d)/2,b=(p+d)/2;
       if(a<0||b<0||a>roof||b>roof)continue;
       // A true replacement does not retain the original edge.
       if(trip.some(e=>e[0]===a&&e[1]===b))continue;
       let key=a+","+b;if(!splits.has(key))splits.set(key,[]);
       splits.get(key).push(trip);oddTriples++;
     }}
   function withSplit(row,typ){
     put(row,typ);
     for(let j=0;j<row.length;j++){let [a,b]=row[j];if(a<0||b<0)continue;
       for(let pair of splits.get(a+","+b)||[]){let expanded=[...row.slice(0,j),...row.slice(j+1),...pair];put(expanded,pair.length===3?"splitOdd":typ==="hh"?"splitHH":"splitMixed")}
     }
   }
   for(const es of by.values()){
     let f=es.map(([a,b])=>frac(1,b-a)),sing=new Map(f.map((v,i)=>[key(v),i])),pairs=new Map();
     for(let i=0;i<es.length;i++)for(let j=i+1;j<es.length;j++){let v=add(f[i],f[j]);if(!v[0])continue;let k=key(v);if(!pairs.has(k))pairs.set(k,[]);pairs.get(k).push([i,j]);let z=sing.get(key(neg(v)));if(z!==undefined&&z>j){let row=[es[i],es[j],es[z]];if(valid(row))withSplit(row,"hh")}}
     for(let i=0;i<es.length;i++)for(let j=i+1;j<es.length;j++){
       let v=add(f[i],f[j]);if(!v[0])continue;
       for(let [k,l] of pairs.get(key(neg(v)))||[]){if(k>j){let row=[es[i],es[j],es[k],es[l]];if(valid(row))withSplit(row,"hh")}}
       for(let k=j+1;k<es.length;k++){let w=add(v,f[k]);if(!w[0])continue;for(let [l,m]of pairs.get(key(neg(w)))||[]){if(l>k){let row=[es[i],es[j],es[k],es[l],es[m]];if(valid(row))withSplit(row,"hh")}}}
     }
   }
   for(const x of templates.values()){let novel=x.shapes.some(n=>/fork|star|cycle/.test(n))&&!x.shapes.some(n=>/^path/.test(n));let span=Math.max(...x.edges.flat().filter(v=>v>=0));
     for(let t=0;t+span<=roof;t++){let es=x.edges.map(e=>e.map(v=>v<0?v:v+t));withSplit(es,x.shapes.includes("oddBridge")?"odd":novel?"new":"old")}
   }
   for(const [u,k]of slots)put([],"ends",[[u,k]]);
   let parent=Array.from({length:limit+26},(_,i)=>i),sz=parent.map(()=>1),stack=[];
   const id=v=>v+25;function root(x){while(parent[x]!==x)x=parent[x];return x}
   function union(a,b){a=root(id(a));b=root(id(b));if(a===b)return false;if(sz[a]<sz[b])[a,b]=[b,a];stack.push([a,b,sz[a]]);parent[b]=a;sz[a]+=sz[b];return true}
   function undo(t){while(stack.length>t){let[a,b,s]=stack.pop();parent[b]=b;sz[a]=s}}
   const rule=new Map(Q.map(e=>[mod(e[0],8),e]));for(let u=0;u<=limit;u++){let[a,b]=rule.get(mod(C-u,8));if((u-C+a)/8>=0){let v=u+a-b;if(v>=0&&v<=limit&&!union(u,v))throw Error("bulk tail cycle")}}
   let supports=Array.from({length:h+53+roof},()=>[]),active=all.map(()=>true),cover=Array(h).fill(false),avail=Array(h).fill(0);
   for(let i=0;i<all.length;i++)for(let j of all[i].ids){supports[j].push(i);if(j<h)avail[j]++}
   const deactivated=[],chosen=[];let covered=0,nodes=0,leaves=0,cyclesRejected=0,best=h,bestRows=[],witness=null,anchors=0,anchorLimit=budget,truncatedAnchors=0;
   function select(i){let row=all[i],base=stack.length;for(const [a,b]of row.es){if(!union(a,b)){undo(base);cyclesRejected++;return null}}let d=deactivated.length;for(let j of row.ids){if(j<h){cover[j]=true;covered++}for(let z of supports[j])if(active[z]){active[z]=false;deactivated.push(z);for(let q of all[z].ids)if(q<h)avail[q]--}}
     chosen.push(i);return [base,d]}
   function unselect(i,[base,d]){chosen.pop();while(deactivated.length>d){let z=deactivated.pop();active[z]=true;for(let q of all[z].ids)if(q<h)avail[q]++}for(let j of all[i].ids)if(j<h){cover[j]=false;covered--}undo(base)}
   function dfs(){
     if(++nodes>anchorLimit)return false;
     if(h-covered<best){best=h-covered;bestRows=chosen.slice()}
     if(covered===h){leaves++;if(!chosen.some(i=>all[i].es.some(e=>e.some(v=>v===-1))))return false;witness={edges:sortEdges(chosen.flatMap(i=>all[i].es)),ends:chosen.flatMap(i=>all[i].ends),rows:chosen.map(i=>all[i].typ)};return true}
     let j=-1,sz=Infinity;for(let k=0;k<h;k++)if(!cover[k]&&avail[k]<sz){sz=avail[k];j=k;if(!sz)return false}
     let choices=supports[j].filter(i=>active[i]).sort((a,b)=>all[b].ids.length-all[a].ids.length||a-b);
     for(let i of choices){if(nodes>=anchorLimit)break;let t=select(i);if(t){let ok=dfs();unselect(i,t);if(ok)return true}}
     return false
   }
   // Global minimum-support search, not one repeated DFS per anchor.
   let nov=all.map((r,i)=>r.es.some(e=>e.some(v=>v===-1))?i:-1).filter(i=>i>=0).sort((a,b)=>all[a].ids.reduce((s,j)=>s+(j<h?avail[j]:0),0)/all[a].ids.length-all[b].ids.reduce((s,j)=>s+(j<h?avail[j]:0),0)/all[b].ids.length||a-b);
   for(let i of nov){if(nodes>=budget)break;anchors++;anchorLimit=Math.min(budget,nodes+perAnchor);let t=select(i);if(t){let ok=dfs();unselect(i,t);if(ok)break;if(nodes>=anchorLimit)truncatedAnchors++}}
   return {C,highSlots:h,counts,splitChecks,splitExamples,oddTriples,budget,perAnchor,nodes,anchors,truncatedAnchors,leaves,cyclesRejected,bestMissing:best,bestRows:bestRows.map(i=>({edges:all[i].es,ends:all[i].ends,kind:all[i].typ})),witness,status:witness?"CANDIDATE_CAP":"BOUNDED_NO_CAP"};
 }
 // New odd-label bridge anchored search; not a replay of older inputs.
 let results=[pack(C,budget,2500)];
 return {stats,totalTemplates:templates.size,results};
}
console.log(JSON.stringify(research(Number(process.argv[2]),Number(process.argv[3])),null,2));
