'use strict';
const configurations={
  398:{vertices:[0,3,8,1,7,6,2,5],colors:[0,3,2,1,4]},
  1081:{vertices:[0,7,2,8,3,5,6,4],colors:[2,1,3,0,4]}
};
const cataloguePermutation=[1,3,8,5,6,4,0,7,2];
function puncturePatterns(which,pattern,geom){
 const {pp,pins,old,q,vsub}=geom,{sub}=pp,S=configurations[which];
 const core=S.vertices.map(i=>pins[cataloguePermutation[i]]);let h=0;
 for(let i=0;i<core.length;i++)for(let j=i+1;j<core.length;j++)if(sub(q(vsub(core[i],core[j])),old[S.colors[pattern[h++]]]).length)throw Error('puncture labels');
 return core;
}
function punctureDescriptors(n){
 const out=[],pairs=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  for(let k=j+1;k<n;k++)out.push({kind:'center',args:[i,j,k,-1,-1]});
  for(let f=0;f<5;f++)for(let g=0;g<5;g++)out.push({kind:'pair',args:[i,j,-1,f,g]});
  for(let k=0;k<n;k++)for(let f=0;f<5;f++)out.push({kind:'mixed',args:[i,j,k,f,-1]});
  for(const [k,l] of pairs)out.push({kind:'cross',args:[i,j,k,l,-1]});
  pairs.push([i,j]);
 }
 return out;
}
function mirrorPolynomials(sites,geom){
 const {pp,vsub}=geom,{add,sub,mul,scale,gcd,squarefree}=pp;
 const out=new Set();let count=0;
 function enumMatch(rem,edges){
  if(rem.length){for(let j=1;j<rem.length;j++)enumMatch(rem.filter((_,k)=>k&&k!==j),edges.concat([[rem[0],rem[j]]]));return;}
  count++;
  const [first,last]=edges[0],p=sites[first],q=sites[last],v=vsub(p,q);
  const a=add(scale(v[0],2),v[1]),b=add(v[0],scale(v[1],2));
  let common=[];
  for(const [u,w] of edges.slice(1)){
   const A=sites[u],B=sites[w],z=vsub(A,B);
   const det=sub(mul(v[0],z[1]),mul(v[1],z[0]));
   const dx=sub(add(p[0],q[0]),add(A[0],B[0])),dy=sub(add(p[1],q[1]),add(A[1],B[1]));
   common=gcd(common,det);common=gcd(common,add(mul(a,dx),mul(b,dy)));
  }
  if(!common.length)throw Error('generic unconstrained reflection');
  if(common.length>1)out.add(squarefree(common).join(','));
 }
 enumMatch(sites.map((_,i)=>i),[]);if(count!==105)throw Error('incomplete matchings');
 return [...out];
}
module.exports={configurations,puncturePatterns,punctureDescriptors,mirrorPolynomials};
