/* Deterministic discovery and separate complete labelled replay. Node.js. */
function search(q,r,k){
  const B=k+1, pow=Array.from({length:q},(_,i)=>B**i), Q=pow[q-1], fact=[1];for(let i=1;i<=r;i++)fact[i]=i*fact[i-1];
  const rot=x=>Math.floor(x/B)+(x%B)*Q;
  function canon(x){let m=x,y=rot(x);while(y!==x){m=Math.min(m,y);y=rot(y)}return m}
  function enumerate(sum,fn){function rec(i,n,x){if(i===q-1){fn(x+n*pow[i]);return}for(let j=0;j<=n;j++)rec(i+1,n-j,x+j*pow[i])}rec(0,sum,0)}
  const ids=new Map(), codes=[], weights=[], links=[], parents=[];
  function candidate(x){let id=ids.get(x);if(id!==undefined)return id;id=codes.length;ids.set(x,id);codes.push(x);links.push([]);let den=1,y=x;for(let i=0;i<q;i++){den*=fact[y%B];y=Math.floor(y/B)}let len=1;for(y=rot(x);y!==x;y=rot(y))len++;weights.push(fact[r]/den*len);return id}
  enumerate(k,x=>{if(canon(x)!==x)return;let children=[],y=x;for(let i=0;i<q;i++){if(y%B){let id=candidate(canon(x-pow[i]));if(!children.includes(id))children.push(id)}y=Math.floor(y/B)}const n=parents.length;parents.push(children);for(const i of children)links[i].push(n)});
  const left=links.map(x=>x.length), covered=new Uint8Array(parents.length), chosen=new Uint8Array(codes.length);
  const heap=[];function less(a,b){return a.w*b.n<b.w*a.n||a.w*b.n===b.w*a.n&&a.i<b.i}
  function push(a){let j=heap.length;heap.push(a);while(j){let p=(j-1)>>1;if(!less(a,heap[p]))break;heap[j]=heap[p];j=p}heap[j]=a}
  function pop(){const a=heap[0],z=heap.pop();if(heap.length){let j=0;while(j*2+1<heap.length){let c=j*2+1;if(c+1<heap.length&&less(heap[c+1],heap[c]))c++;if(!less(heap[c],z))break;heap[j]=heap[c];j=c}heap[j]=z}return a}
  for(let i=0;i<codes.length;i++)push({i,w:weights[i],n:left[i]});
  let remaining=parents.length;while(remaining){let a=pop(),i=a.i;if(chosen[i]||!left[i])continue;if(left[i]!==a.n){push({i,w:a.w,n:left[i]});continue}chosen[i]=1;for(const p of links[i])if(!covered[p]){covered[p]=1;remaining--;for(const j of parents[p])left[j]--}}
  const counts=parents.map(a=>a.reduce((s,i)=>s+chosen[i],0));for(const i of [...codes.keys()].filter(i=>chosen[i]).sort((a,b)=>weights[b]-weights[a]||a-b)){if(links[i].every(p=>counts[p]>1)){chosen[i]=0;for(const p of links[i])counts[p]--}}
  return {q,r,k,candidate_orbits:codes.length,parent_orbits:parents.length,selected:codes.filter((x,i)=>chosen[i]).sort((a,b)=>a-b),search_cost:weights.reduce((s,w,i)=>s+w*chosen[i],0)};
}
function verify(data){
 const {q,r,k,selected,search_cost}=data,B=k+1,pow=Array.from({length:q},(_,i)=>B**i),Q=pow[q-1],rot=x=>Math.floor(x/B)+(x%B)*Q;
 const missing=new Set();for(const x of selected){if(missing.has(x))throw Error("duplicate seed orbit");let y=x;do{missing.add(y);y=rot(y)}while(y!==x)}
 function enumerate(sum,fn){const a=Array(q).fill(0);function rec(i,n,x){if(i===q-1){a[i]=n;fn(x+n*pow[i],a);return}for(let j=0;j<=n;j++){a[i]=j;rec(i+1,n-j,x+j*pow[i])}}rec(0,sum,0)}
 let nparents=0,tests=0;enumerate(k,(x,a)=>{nparents++;let hit=false;for(let i=0;i<q;i++)if(a[i]>0){tests++;if(missing.has(x-pow[i]))hit=true}if(!hit)throw Error("uncovered parent "+x)});
 function choose(n,m){let z=1;for(let j=1;j<=m;j++)z=z*(n-j+1)/j;return z}
 let cost=0,nrank=0,seen=0,total=0;enumerate(r,(x,a)=>{nrank++;let w=1,n=r;for(const v of a){w*=choose(n,v);n-=v}total+=w;if(missing.has(x)){cost+=w;seen++}});
 if(seen!==missing.size||cost!==search_cost||total!==q**r||!Number.isSafeInteger(cost))throw Error("weight check failed");
 return {q,r,k,cost,denominator:q**r,coefficient:cost/q,lower_numerator:q**r-cost,labelled_parents:nparents,deletion_tests:tests,labelled_rank_patterns:nrank,missing_patterns:seen,selected_orbits:selected.length,candidate_orbits:data.candidate_orbits,parent_orbits:data.parent_orbits}
}
const expected=[{"q":10,"r":10,"k":11,"cost":2305058500,"denominator":10000000000,"coefficient":230505850,"lower_numerator":7694941500,"labelled_parents":167960,"deletion_tests":923780,"labelled_rank_patterns":92378,"missing_patterns":31301,"selected_orbits":3136,"candidate_orbits":9252,"parent_orbits":16796},{"q":11,"r":11,"k":12,"cost":61843243517,"denominator":285311670611,"coefficient":5622113047,"lower_numerator":223468427094,"labelled_parents":646646,"deletion_tests":3879876,"labelled_rank_patterns":352716,"missing_patterns":112816,"selected_orbits":10256,"candidate_orbits":32066,"parent_orbits":58786}];
const actual=[[10,10,11],[11,11,12]].map(args=>verify(search(...args)));
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error('receipt mismatch');
console.log(JSON.stringify(actual,null,2));
