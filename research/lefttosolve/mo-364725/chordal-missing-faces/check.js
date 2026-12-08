'use strict';
function check(){
 const m=24, bit=i=>1<<i, mask=(...vs)=>vs.reduce((a,b)=>a|bit(b),0), size=x=>{let n=0;while(x){x&=x-1;n++}return n}, vertices=x=>Array.from({length:m},(_,i)=>i).filter(i=>x&bit(i)), facets=x=>vertices(x).map(i=>x^bit(i));
 const assert=(p,msg)=>{if(!p)throw Error(msg)};
 const comb=(n,k,start=0,p=0)=>k===0?[p]:Array.from({length:n-start-k+1},(_,i)=>i+start).flatMap(i=>comb(n,k-1,i+1,p|bit(i)));
 const all=Array.from({length:5},(_,k)=>comb(m,k));
 const Y=all.map((a,k)=>new Set(k===4?a.filter(x=>x&1):a));
 const X=Y.map(s=>new Set(s)), removals=[];
 const collapse=(r,h)=>{assert(size(r)===3&&size(h)===4&&(r&h)===r&&X[3].has(r)&&X[4].has(h),"pair absent");assert([...X[4]].filter(x=>(x&r)===r).length===1,"not free");X[3].delete(r);X[4].delete(h);removals.push([r,h]);};
 for(let j=4;j<m;j++)collapse(mask(1,2,j),mask(0,1,2,j));
 collapse(mask(0,1,2),mask(0,1,2,3));
 for(const [a,b] of [[3,4],[5,6],[7,8]])for(let j=b+1;j<m;j++)collapse(mask(a,b,j),mask(0,a,b,j));
 for(const t of [[1,9,10],[9,10,11],[10,11,12]])collapse(mask(...t),mask(0,...t));
 const M=all[3].filter(x=>!X[3].has(x));assert(M.length===removals.length,"missing count");assert(M.length>=3*(m-3),"not R2.H2 range");assert(M.reduce((a,b)=>a|b,0)===(1<<m)-1,"unused missing-face vertex");
 const closed=Z=>Z.every((s,k)=>k===0||[...s].every(x=>facets(x).every(r=>Z[k-1].has(r))));
 assert(closed(Y)&&closed(X)&&X[2].size===all[2].length,"not full preceding layer");
 const adj=(a,b)=>a!==b&&size(a&b)===2;
 const rankBasis=new Map();for(const h of all[4]){let z=0n;for(let i=0;i<M.length;i++)if((M[i]&h)===M[i])z|=1n<<BigInt(i);while(z){const j=z.toString(2).length-1;if(rankBasis.has(j))z^=rankBasis.get(j);else{rankBasis.set(j,z);break;}}}
 assert(rankBasis.size===M.length,"relative rows not independent");
 const Z=X.map(s=>new Set(s)), remaining=new Set(M), additions=[];
 while(remaining.size){const r=[...remaining].sort((a,b)=>a-b).find(a=>{const ns=[...remaining].filter(b=>adj(a,b));return ns.every((b,i)=>ns.slice(i+1).every(c=>adj(b,c)));});assert(r!==undefined,"not chordal");
 const h=Array.from({length:m},(_,i)=>i).filter(i=>!(r&bit(i))).map(i=>r|bit(i)).find(h=>facets(h).filter(q=>remaining.has(q)).length===1);
 assert(h!==undefined&&!Z[4].has(h)&&!Z[3].has(r),"no private coface");assert(facets(h).every(q=>q===r||Z[3].has(q))&&facets(r).every(q=>Z[2].has(q)),"invalid expansion");
 Z[3].add(r);Z[4].add(h);remaining.delete(r);additions.push([r,h]);
 }
 assert(closed(Z)&&Z[3].size===all[3].length&&X.every((s,k)=>[...s].every(x=>Z[k].has(x))),"not completion");
 const entry=(r,h)=>{if((r&h)!==r)return 0;const j=vertices(h^r)[0];return vertices(h).filter(i=>i<j).length%2?-1:1;};
 let det=1;for(let i=0;i<additions.length;i++){det*=entry(...additions[i]);for(let j=i+1;j<additions.length;j++)assert(entry(additions[j][0],additions[i][1])===0,"not triangular");}
 const count=Z=>Z.slice(1).map(s=>s.size);
 const edgeCount=M.reduce((s,a,i)=>s+M.slice(i+1).filter(b=>adj(a,b)).length,0);
 let p4=null;outer:for(const a of M)for(const b of M.filter(x=>adj(a,x)))for(const c of M.filter(x=>adj(b,x)&&x!==a&&!adj(a,x)))for(const d of M.filter(x=>adj(c,x)&&x!==a&&x!==b&&!adj(a,x)&&!adj(b,x))){p4=[a,b,c,d];break outer;}
 assert(p4!==null,"cograph example");
 return {m,n:3,threshold:3*(m-3),missingFaces:M.length,missingFaceJohnsonEdges:edgeCount,binaryRank:rankBasis.size,originalFaces:count(X),completedFaces:count(Z),originalConeFaces:count(Y),privateExpansionCount:additions.length,relativeMinorDeterminant:det,noVertexAvoidedByMissingFaces:true,inducedP4:p4.map(vertices),collapsePairs:removals.map(p=>p.map(vertices)),expansionPairs:additions.map(p=>p.map(vertices))};
}
console.log(JSON.stringify(check(), null, 2));
