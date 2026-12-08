'use strict';
const H=require('./three-old-subsets.js'),P=require('../five-chord/projection.js'),G=require('../five-chord/grade.js'),St=require('../five-chord/sturm.js'),{parse}=require('../five-chord/group-palettes.js');
const {C,key,sub,mul,sq,gcd}=P;
function census(F,root,input){
 const eq=root?G.eqTester(F,root):f=>!f.length,equal=(a,b)=>eq(H.subF(a,b));
 const v=[H.center],wanted=[H.center],base=H.sites;
 for(const r of input.rows){
   if(r.p.length&&!eq(r.p))continue;
   const c=r.c;if(eq(c.d)||eq(sub(H.norm(c.x,c.y),sq(c.d)))||eq(c.x)&&eq(c.y))continue;
   const spokes=base.map(p=>H.dist(c,p));
   const ids=spokes.map(d=>H.oldL.findIndex(v=>equal(d,v))),known=ids.map((v,i)=>v>=0?i:-1).filter(i=>i>=0);
   if(known[0]!==r.i||known[1]!==r.j||known[2]!==r.k||ids[r.i]!==r.l||ids[r.j]!==r.m||ids[r.k]!==r.n)continue;
   const fresh=[];for(let i=0;i<6;i++)if(ids[i]===-1&&!fresh.some(x=>equal(x,spokes[i])))fresh.push(spokes[i]);
   if(fresh.length<=2)v.push(c);
 }
 const points=[...base,...v],labels=[...H.oldL];
 function id(r){let z=labels.findIndex(x=>equal(x,r));if(z<0){z=labels.length;labels.push(H.reduceF(r))}return z}
 const dist=points.map((p,i)=>points.map((q,j)=>j<i?id(H.dist(p,q)):-1));
 const sets=[],chosen=[0,1,2,3,4,5],start=new Set([0,1,2,3]);
 function visit(last,colors){
   if(chosen.length===11){sets.push({picked:chosen.slice(6),colors:[...colors].sort((a,b)=>a-b)});return}
   for(let j=last+1;j<points.length;j++){const more=new Set(colors);for(const i of chosen)more.add(dist[j][i]);if(more.size>8)continue;
     chosen.push(j);visit(j,more);chosen.pop()}
 }
 visit(5,start);
 return {sets,points,labels,dist};
}
function inSector(f,q){
 const l=BigInt(q.l),h=BigInt(q.h),U=1n<<72n;
 if(h<=0n||l*3n>=U)return false;
 if(St.sign(f,0n,1n)===0&&l<0n&&h>=0n)return false;
 if(St.sign(f,1n,3n)===0&&l*3n<U&&h*3n>=U)return false;
 return true;
}
module.exports={census,inSector};
