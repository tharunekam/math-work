'use strict';
function check(){
 const m=24,bit=i=>1<<i,mask=(...v)=>v.reduce((a,b)=>a|bit(b),0),vs=x=>Array.from({length:m},(_,i)=>i).filter(i=>x&bit(i)),facets=x=>vs(x).map(i=>x^bit(i));
 const ok=(p,msg)=>{if(!p)throw Error(msg)};
 const comb=(k,start=0,p=0)=>k===0?[p]:Array.from({length:m-start-k+1},(_,i)=>i+start).flatMap(i=>comb(k-1,i+1,p|bit(i)));
 const all=Array.from({length:5},(_,k)=>comb(k)),Y=all.map((a,k)=>new Set(k===4?a.filter(x=>x&1):a)),X=Y.map(s=>new Set(s)),removals=[];
 const collapse=(r,h)=>{ok(X[3].has(r)&&X[4].has(h)&&facets(h).includes(r),"pair");ok([...X[4]].filter(x=>(x&r)===r).length===1,"not free");X[3].delete(r);X[4].delete(h);removals.push([r,h]);};
 for(let j=4;j<m;j++)collapse(mask(1,2,j),mask(0,1,2,j));
 collapse(mask(0,1,2),mask(0,1,2,3));
 for(let a=3;a<=9;a++)for(let b=10;b<=16;b++)for(let c=17;c<=23;c++)collapse(mask(a,b,c),mask(0,a,b,c));
 collapse(mask(3,4,10),mask(0,3,4,10));
 const M=all[3].filter(x=>!X[3].has(x)),index=new Map(M.map((x,i)=>[x,i]));
 ok(M.length===removals.length&&M.length>=3*(m-3),"range");
 ok(M.reduce((a,b)=>a|b,0)===(1<<m)-1,"common excluded vertex");
 const closed=Z=>Z.every((s,k)=>k===0||[...s].every(x=>facets(x).every(r=>Z[k-1].has(r))));
 ok(closed(X)&&closed(Y),"closure");
 const rows=all[4].map(h=>({h,e:facets(h).map((r,i)=>[index.get(r),i%2?-1:1]).filter(([j])=>j!==undefined)})).filter(r=>r.e.length);
 const rank=(es)=>{const b=new Map();for(const e of es){let z=0n;for(const [i,v] of e)if(v%2)z^=1n<<BigInt(i);while(z){const j=z.toString(2).length-1;if(b.has(j))z^=b.get(j);else{b.set(j,z);break;}}}return b.size};
 ok(rank(rows.map(r=>r.e))===M.length,"binary exactness");
 const dsu=n=>{const p=Array.from({length:n},(_,i)=>i);const root=i=>p[i]===i?i:(p[i]=root(p[i]));return {root,join:(i,j)=>{i=root(i);j=root(j);if(i===j)return false;p[j]=i;return true}}};
 const uf=dsu(M.length),tree=[],adj=M.map(()=>[]);
 for(const r of rows)if(r.e.length===2){const [[a,s],[b,t]]=r.e;if(uf.join(a,b)){tree.push(r);adj[a].push([b,-s*t]);adj[b].push([a,-s*t]);}}
 const comp=Array(M.length).fill(-1),sign=Array(M.length).fill(0),roots=[];
 for(let i=0;i<M.length;i++)if(comp[i]===-1){let c=roots.length;roots.push(i);comp[i]=c;sign[i]=1;const stack=[i];while(stack.length){const a=stack.pop();for(const [b,s] of adj[a])if(comp[b]===-1){comp[b]=c;sign[b]=s*sign[a];stack.push(b);}}}
 ok(tree.length+roots.length===M.length,"forest count");
 const projected=rows.map(r=>{const v=new Map();for(const [j,s] of r.e)v.set(comp[j],(v.get(comp[j])||0)+s*sign[j]);return {r,e:[...v].filter(([,s])=>s!==0)}});
 ok(tree.every(r=>projected.find(x=>x.r===r).e.length===0),"tree projection");
 const good=projected.filter(x=>x.e.length>0&&x.e.length<=2&&x.e.every(([,s])=>Math.abs(s)===1));
 ok(rank(good.map(x=>x.e))===roots.length,"good quotient rank");
 const uf2=dsu(roots.length),second=[];
 for(const x of good)if(x.e.length===2&&uf2.join(x.e[0][0],x.e[1][0]))second.push(x.r);
 const seen=new Set();for(const x of good)if(x.e.length===1){const a=uf2.root(x.e[0][0]);if(!seen.has(a)){seen.add(a);second.push(x.r)}}
 ok(second.length===roots.length,"rooted quotient forest");
 const selected=tree.concat(second);ok(new Set(selected).size===M.length,"duplicate row");
 // Exact sparse integer elimination of the actual square physical minor.
 const B=selected.map(r=>new Map(r.e));let det=1n;
 for(let j=0;j<M.length;j++){const k=B.findIndex((r,i)=>i>=j&&Math.abs(r.get(j)||0)===1);ok(k>=j,"no unit pivot "+j);if(k!==j){[B[k],B[j]]=[B[j],B[k]];det=-det;}const p=B[j].get(j);det*=BigInt(p);
 for(let i=j+1;i<B.length;i++){const q=B[i].get(j)||0;if(q)for(const [l,s] of B[j]){const z=(B[i].get(l)||0)-q*p*s;ok(Number.isSafeInteger(z),"unsafe integer");if(z)B[i].set(l,z);else B[i].delete(l)}}}
 ok(det===1n||det===-1n,"determinant");
 const Z=X.map(s=>new Set(s));for(const r of M)Z[3].add(r);for(const r of selected){ok(!Z[4].has(r.h),"old coface");Z[4].add(r.h);}
 ok(closed(Z)&&X.every((s,k)=>[...s].every(x=>Z[k].has(x)))&&Z[3].size===all[3].length,"completion");
 const cycle=[[5,11,18],[5,12,18],[5,12,19],[5,11,19]].map(v=>mask(...v));
 ok(cycle.every(r=>index.has(r)),"cycle missing");
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)ok((vs(cycle[i]&cycle[j]).length===2)===(j-i===1||j-i===3),"induced C4");
 const histogram={};for(const r of rows)histogram[r.e.length]=(histogram[r.e.length]||0)+1;
 const count=Z=>Z.slice(1).map(s=>s.size);
 return {m,n:3,threshold:3*(m-3),missing:M.length,rank:rank(rows.map(r=>r.e)),cofaceMultiplicity:histogram,forestRows:tree.length,forestComponents:roots.length,goodQuotientRows:good.length,goodQuotientRank:rank(good.map(x=>x.e)),badNonzeroQuotientRows:projected.filter(x=>x.e.length&&!good.includes(x)).length,determinant:det.toString(),originalFaces:count(X),completedFaces:count(Z),inducedC4:cycle.map(vs),collapsePairs:removals.map(p=>p.map(vs)),missingFaces:M.map(vs),chosenCofaces:selected.map(r=>vs(r.h)),signs:sign,components:comp};
}
console.log(JSON.stringify(check(),null,2));
