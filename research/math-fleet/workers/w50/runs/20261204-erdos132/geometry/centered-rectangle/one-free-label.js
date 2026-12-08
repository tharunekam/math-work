'use strict';
const R=require('./radial-fields.js'),F=require('../centered-square/full-seed.js'),B=require('../four-six-ruler/observer-bank.js');
const {add,sub,sc,mul,sq}=F;
function oneUnused(L,D,C,hex,root,bank){
 const K=R.field(root,bank),eq=K.eq,pos=K.pos,M=R.context(D,C,hex),e=new Map(),include=p=>e.set(p.join(),p);
 if(!pos(C)||!pos(sub([M.a],C))||eq(C)||eq(sub([M.a],C))||L.some(v=>!pos(v)||eq(v))||L.some((v,j)=>L.slice(0,j).some(q=>eq(sub(v,q)))))return {spokeCandidates:0,valid:0,knownPositions:0,unknownPairValues:0,max:0,hits:[]};
 // With denominator 2D, these are all instances of the eighth length occurring on a spoke to a frame pin.
 for(const x of L){include(sc(sub(x,[2n*D]),2));include(sc(add(x,[D]),2));for(const y of L){include(sub(add(x,y),[2n*D]));include(sc(sub(add(sc(x,2),[2n*D]),y),2));}}
 const hits=[];let valid=0,max=0;const twice=R.context(2n*D,sc(C,2),hex),K2=L.map(q=>sc(q,2));for(const z of e.values()){const g=R.grade([...K2,z],twice,eq,pos);if(g.valid)valid++;max=Math.max(max,g.n);if(g.hit)hits.push({spoke:z.map(String)});}
 const sites=[],has=p=>L.some(q=>eq(sub(q,p)));for(const [r,k]of L.entries()){if(eq(sub(k,[D])))continue;const m=add(k,[D]),axis=L.map(v=>sub(m,v)).filter(X=>has(add(m,X)));
  for(const X of axis)for(const Y of axis)if(!eq(sub(sc(Y,M.a),mul(C,X)))&&!eq(sub(sc(X,M.a),mul(C,Y)))&&eq(sub(M.metric(X,Y),sc(mul(k,M.H),4n*D))))sites.push({r,X,Y});}
 const colors=L.map(k=>sc(mul(k,M.H),4n*D)),old=colors.length,graph=sites.map(()=>[]);
 for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const f=sites[i],g=sites[j],v=M.metric(sub(f.X,g.X),sub(f.Y,g.Y));let c=colors.findIndex(k=>eq(sub(v,k)));if(c<0){c=colors.length;colors.push(v);}graph[i][j]=c;}
 function feasible(extra){function visit(ids,n,count){if(n>=12)return true;for(let j=0;j<ids.length&&n+ids.length-j>=12;j++){const k=ids[j],r=sites[k].r;if(count[r]>=4)continue;count[r]++;const b=visit(ids.slice(j+1).filter(v=>graph[v][k]<old||graph[v][k]===extra),n+1,count);count[r]--;if(b)return true;}return false;}return visit(sites.map((_,i)=>i),0,Array(7).fill(0));}
 for(let j=old-1;j<colors.length;j++)if(feasible(j))hits.push({pairColor:j});return {spokeCandidates:e.size,valid,knownPositions:sites.length,unknownPairValues:colors.length-old,max,hits};
}
module.exports={oneUnused};