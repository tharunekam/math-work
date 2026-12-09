/* Deterministic greedy orbit cover and full labelled replay. Node.js. */
function search(){
const q=11,r=10,k=12,B=13,P=Array.from({length:q},(_,i)=>B**i),Q=P[q-1],fact=[1];for(let j=1;j<=r;j++)fact[j]=j*fact[j-1];
const rot=x=>Math.floor(x/B)+(x%B)*Q,canon=x=>{let m=x;for(let y=rot(x);y!==x;y=rot(y))m=Math.min(m,y);return m};
function enumerate(n,fn){const a=Array(q).fill(0);function rec(i,s,x){if(i===q-1){a[i]=s;fn(x+s*P[i],a);return}for(let j=0;j<=s;j++){a[i]=j;rec(i+1,s-j,x+j*P[i])}}rec(0,n,0)}
const ids=new Map(),codes=[],weights=[],links=[],parents=[];
function get(x){let i=ids.get(x);if(i!==undefined)return i;i=codes.length;ids.set(x,i);codes.push(x);links.push([]);let den=1,y=x;for(let j=0;j<q;j++){den*=fact[y%B];y=Math.floor(y/B)}let len=1;for(y=rot(x);y!==x;y=rot(y))len++;weights.push(fact[r]/den*len);return i}
enumerate(k,(x,a)=>{if(canon(x)!==x)return;let set=new Set();for(let i=0;i<q;i++)if(a[i])for(let j=i;j<q;j++)if(a[j]>(j===i?1:0))set.add(get(canon(x-P[i]-P[j])));const c=[...set],p=parents.length;parents.push(c);for(const i of c)links[i].push(p)});
const left=links.map(x=>x.length),hit=new Uint8Array(parents.length),chosen=new Uint8Array(codes.length),heap=[];
function less(a,b){const l=a.w*b.n,h=b.w*a.n;return l<h||l===h&&a.i<b.i}
function push(a){let j=heap.length;heap.push(a);while(j){let p=(j-1)>>1;if(!less(a,heap[p]))break;heap[j]=heap[p];j=p}heap[j]=a}
function pop(){const a=heap[0],z=heap.pop();if(heap.length){let j=0;while(j*2+1<heap.length){let c=2*j+1;if(c+1<heap.length&&less(heap[c+1],heap[c]))c++;if(!less(heap[c],z))break;heap[j]=heap[c];j=c}heap[j]=z}return a}
for(let i=0;i<codes.length;i++)push({i,w:weights[i],n:left[i]});let n=parents.length;while(n){let a=pop(),i=a.i;if(chosen[i]||!left[i])continue;if(a.n!==left[i]){push({i,w:a.w,n:left[i]});continue}chosen[i]=1;for(const p of links[i])if(!hit[p]){hit[p]=1;n--;for(const j of parents[p])left[j]--}}
const counts=parents.map(a=>a.reduce((s,i)=>s+chosen[i],0));for(const i of [...codes.keys()].filter(i=>chosen[i]).sort((a,b)=>weights[b]-weights[a]||a-b)){if(links[i].every(p=>counts[p]>1)){chosen[i]=0;for(const p of links[i])counts[p]--}}
return {selected:codes.filter((x,i)=>chosen[i]).sort((a,b)=>a-b),cost:weights.reduce((s,w,i)=>s+w*chosen[i],0),candidate_orbits:codes.length,parent_orbits:parents.length};
}
function verify(d){const q=11,r=10,k=12,B=13,P=Array.from({length:q},(_,i)=>B**i),Q=P[q-1],M=new Set();for(const x of d.selected){if(M.has(x))throw Error("duplicate orbit");let y=x;do{M.add(y);y=Math.floor(y/B)+(y%B)*Q}while(y!==x)}
function enumerate(n,fn){const a=Array(q).fill(0);function rec(i,s,x){if(i===q-1){a[i]=s;fn(x+s*P[i],a);return}for(let j=0;j<=s;j++){a[i]=j;rec(i+1,s-j,x+j*P[i])}}rec(0,n,0)}
let labelled_parents=0,deletion_tests=0;enumerate(k,(x,a)=>{labelled_parents++;let yes=false;for(let i=0;i<q;i++)if(a[i])for(let j=0;j<q;j++)if(a[j]>(i===j?1:0)){deletion_tests++;if(M.has(x-P[i]-P[j]))yes=true}if(!yes)throw Error("uncovered "+x)});
function choose(n,m){let w=1;for(let i=1;i<=m;i++)w=w*(n-i+1)/i;return w}
let cost=0,total=0,labelled_rank_patterns=0,seen=0;enumerate(r,(x,a)=>{labelled_rank_patterns++;let n=r,w=1;for(const v of a){w*=choose(n,v);n-=v}total+=w;if(M.has(x)){cost+=w;seen++}});if(cost!==d.cost||total!==q**r||seen!==M.size||!Number.isSafeInteger(cost))throw Error("weight mismatch");
return {q,r,k,cost,denominator:q**r,lower_numerator:q**r-cost,coefficient:cost/q,labelled_parents,deletion_tests,labelled_rank_patterns,missing_patterns:seen,candidate_orbits:d.candidate_orbits,parent_orbits:d.parent_orbits,selected_orbits:d.selected.length}
}
const actual=verify(search()),expected={"q":11,"r":10,"k":12,"cost":1927539416,"denominator":25937424601,"lower_numerator":24009885185,"coefficient":175230856,"labelled_parents":646646,"deletion_tests":22355476,"labelled_rank_patterns":184756,"missing_patterns":26488,"candidate_orbits":16796,"parent_orbits":58786,"selected_orbits":2408};
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error('receipt mismatch');console.log(JSON.stringify(actual,null,2));
