
function canon(G){
 const n=G.length, keys=G.map((r,i)=>[0,1,2,3,4].map(c=>r.filter(v=>v===c).length).join(''));
 const groups=[...new Set(keys)].sort().map(k=>keys.map((v,i)=>v===k?i:-1).filter(i=>i>=0));let best=null;
 function choose(g,prefix,tail){if(g===groups.length){let v='';for(let h=0;h<n;h++)for(let j=0;j<h;j++)v+=G[prefix[h]][prefix[j]];if(best===null||v<best)best=v;return}
  if(!tail.length){choose(g+1,prefix,groups[g+1]||[]);return}
  for(let j=0;j<tail.length;j++)choose(g,prefix.concat(tail[j]),tail.filter((_,i)=>i!==j))}
 choose(0,[],groups[0]||[]);return n+':'+best;
}
const maximal=new Map();
const safe=x=>{const y=Number(x);if(!Number.isSafeInteger(y)||BigInt(y)!==x)throw Error("quadratic coefficient out of range");return y};
const K=(a,b=0)=>[a,b], add=(a,b)=>K(safe(BigInt(a[0])+BigInt(b[0])),safe(BigInt(a[1])+BigInt(b[1]))),sub=(a,b)=>K(safe(BigInt(a[0])-BigInt(b[0])),safe(BigInt(a[1])-BigInt(b[1]))),mul=(a,b)=>K(safe(BigInt(a[0])*BigInt(b[0])+3n*BigInt(a[1])*BigInt(b[1])),safe(BigInt(a[0])*BigInt(b[1])+BigInt(a[1])*BigInt(b[0]))),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],sq=a=>mul(a,a),z=K(0),four=K(4);
const lo=K(2,-1),hi=K(2,1),L=[lo,K(1),K(2),hi,K(6)],L0=[z,...L];
function graph(d,e,m,line){
 const g=sub(add(d,e),m),det=sub(mul(four,mul(d,e)),sq(g)),u=p=>sub(add(p[0],d),p[1]),v=p=>sub(add(p[0],e),p[2]);
 const F=(x,y)=>line?sq(x):sub(add(mul(e,sq(x)),mul(d,sq(y))),mul(g,mul(x,y))),den=line?mul(four,d):det;
 if(eq(den,z))return;
 const V=L0.flatMap(r=>L0.flatMap(t=>L0.map(s=>[r,t,s]))).filter(p=>(!line||eq(p[0],p[2]))&&eq(mul(den,p[0]),F(u(p),v(p))));
 const D=V.map(p=>V.map(q=>L.findIndex(f=>eq(mul(den,f),F(sub(u(p),u(q)),sub(v(p),v(q)))))));
 const tgt=L.findIndex(t=>eq(t,d)),good=(i,j)=>D[i][j]!==-1,hit=(i,j)=>D[i][j]===tgt;

 const sg=a=>a[0]===0?Math.sign(a[1]):a[1]===0||a[0]*a[1]>0?Math.sign(a[0]):Math.sign(a[0])*Math.sign(a[0]*a[0]-3*a[1]*a[1]);
 if(sg(den)<=0)return;
 const clique=(sel,possible,used)=>{if(possible.length===0&&!used.length){const G=sel.map(i=>sel.map(j=>D[i][j]));const key=canon(G);if(!maximal.has(key))maximal.set(key,{key,n:sel.length,frac:{d,e,m,line},V:sel.map(i=>V[i]),G});return}
   while(possible.length){const p=possible.pop();clique(sel.concat(p),possible.filter(q=>good(p,q)),used.filter(q=>good(p,q)));used.push(p)}};
 clique([],V.map((_,i)=>i),[]);
}

for(let d of L){graph(d,z,d,true);for(let e of L)for(let m of L)graph(d,e,m,false)}
const templates=[...maximal.values()].sort((x,y)=>y.n-x.n||x.key.localeCompare(y.key));const covered=new Set(),masters=[];
function subsets(G,sel,i){if(i===G.length){if(sel.length>=2)covered.add(canon(sel.map(i=>sel.map(j=>G[i][j]))));return}subsets(G,sel,i+1);subsets(G,sel.concat(i),i+1)}
for(let r of templates)if(!covered.has(r.key)){masters.push(r);subsets(r.G,[],0)}

// Check explicit realizations, with squared distances uniformly doubled.
function colour(num,den){const answer=L.findIndex(t=>eq(mul(t,K(den)),num));if(answer<0)throw Error("coordinate model has outside length");return answer}
const model=(sites,norm,den)=>sites.map((p,i)=>sites.map((q,j)=>i===j?-1:colour(norm(p,q),den)));
const radii=[K(1),K(1,1),K(-2,-1)];
const nine=model(radii.flatMap(t=>[0,1,2].map(j=>[t,j])),([a,i],[b,j])=>
  mul(lo,sub(add(sq(a),sq(b)),mul(K(i===j?2:-1),mul(a,b)))),3);
const six=model([[K(0,1),z],[K(0,-1),z],[K(1),z],[K(-1),z],[z,K(1)],[z,K(-1)]],
  ([x,y],[u,v])=>add(sq(sub(x,u)),sq(sub(y,v))),2);
const fourModel=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>i===j?-1:i===0||j===0?2:4));
const explicit=[nine,six,fourModel].map(canon).sort(),observed=masters.filter(r=>r.n>=4).map(r=>r.key).sort();
if(JSON.stringify(explicit)!==JSON.stringify(observed))throw Error('coordinate classification mismatch');
const output={inputFrameMaximalTypes:templates.length,metricTypesSizeAtLeastTwo:covered.size,
  maximalSizes:masters.map(r=>r.n),largeCanonicalKeys:explicit,otherMaximalTriangles:masters.filter(r=>r.n===3).map(r=>r.key)};
console.log(JSON.stringify(output,null,2));
