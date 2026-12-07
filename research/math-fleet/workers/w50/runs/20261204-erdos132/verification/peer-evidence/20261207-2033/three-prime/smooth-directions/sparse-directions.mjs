import {smoothZero} from './sparse-torsion.mjs';
import {coset} from './saturated-projection.mjs';
import {openBox} from './rational-cones.mjs';
import {secondFamily,mergeFamily} from './terminal-geometry.mjs';
import {simpleArm} from '../ternary-triangles/uniform/first-arm.mjs';
import {twoLegTerms} from '../ternary-triangles/uniform/two-legs.mjs';
import {collarTerms} from '../ternary-triangles/uniform/collar-expression.mjs';
export function allDirections(options={}){
 const D=options.denominator||6**8, otherPrime=options.otherPrime||3, mod=x=>(x%D+D)%D, pivot=new Set(), calls=[];
 const solve=(terms,n,receive)=>{const s=smoothZero(terms,n,receive,options);for(const g of s.divisors)pivot.add(g);calls.push({terms:terms.length,n,nodes:s.nodes,solutions:s.total});return s;};
 const signed=(terms,oldD)=>terms.map(t=>({v:t.v,c:mod(t.h*D/4+t.c*D/oldD)}));
 const box=[[[1,0,0],1],[[-1,0,0],1],[[0,1,0],1],[[0,-1,0],1],[[0,0,1],1],[[0,0,-1],1],[[1,-1,0],1],[[-1,1,0],1]];
 const ordered=[[[-1,0],0],[[1,-1],0],[[0,1],1],[[1,0],1],[[-1,0],1],[[0,-1],1]];
 const circle=[[[-1,0],0],[[1,0],1],[[0,1],1],[[0,-1],1]], last=[[[-1,0],0],[[1,0],1],[[0,1],1,false],[[0,-1],1,false]];
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function primePower(x){const n=D/gcd(x,D);let a=n,b=n;while(a%2===0)a/=2;while(b%otherPrime===0)b/=otherPrime;return a===1||b===1;}
 function fixed(F,w){if(!F[0].v.every((_,j)=>F.reduce((s,t,i)=>s+w[i]*t.v[j],0)===0))return null;return mod(F.reduce((s,t,i)=>s+w[i]*t.c,0));}
 function forbidden(F,list){return list.some(([w,d])=>{const x=fixed(F,w);return x!==null&&primePower(mod(x+d));});}
 function projected(terms,n,project){const all=new Map;
 const s=solve(terms,n,f=>{const c=coset(project(f),D);all.set(c.key,c);});return [all,s.nodes];}
 let singles=[],pairs=[],triangles=[],thirdSteps=[];
 for(let k=0;k<3;k++){
  const [all,nodes]=projected(signed(simpleArm(0,0,0,0,k),3**12),4,F=>F.slice(0,3));let mirror=0,empty=0,removed=0;
  for(const c of all.values()){if(fixed(c.F,[1,0,1])===0||fixed(c.F,[0,1,1])===0){mirror++;continue;}
   if(forbidden(c.F,[[[1,0,0],0],[[0,1,0],0],[[0,0,1],0],[[1,-1,0],0]])){removed++;continue;}
   if(openBox(c,[0,0,0],box,D))throw Error('unresolved first arm');empty++;}
  singles.push({k,nodes,mirror,empty,forbidden:removed});
 }
 for(const i of [1,2])for(const j of [0,2]){
  const [all,nodes]=projected(signed(twoLegTerms(0,0,i,j,0),3**12),3,F=>F.slice(0,2));let empty=0,removed=0;
  for(const c of all.values()){if(!openBox(c,[0,0],ordered,D)){empty++;continue;}if(!forbidden(c.F,[[[1,0],0],[[0,1],0],[[1,-1],0]]))throw Error('unresolved pair');removed++;}
  pairs.push({i,j,nodes,empty,forbidden:removed});
 }
 if(!options.triangleFree){
 for(let k=0;k<3;k++){
  const project=([a,q])=>[a,{c:mod(q.c-a.c),v:q.v.map((t,j)=>t-a.v[j])}];
  const [all,nodes]=projected(signed(collarTerms(0,0,0,k),3**12),3,project);let one=0,tau=0,empty=0,removed=0;
  for(const c of all.values()){const d=fixed(c.F,[-1,1]);if(d===0){one++;continue;}if(d===5*D/6){tau++;continue;}
   if(!openBox(c,[0,0],circle,D)){empty++;continue;}if(!forbidden(c.F,[[[1,0],0],[[1,0],-D/6],[[0,1],0]]))throw Error('unresolved triangle branch');removed++;}
  triangles.push({k,nodes,one,tau,empty,forbidden:removed});
 }}
 let F=[[{c:0,v:[1,0]},{c:0,v:[0,1]}]];
 if(!options.triangleFree)for(let t=0;t<3;t++){
  let nodes=0;const next=new Map;
  for(const G of F)for(let k=0;k<2;k++){const out=solve(signed(secondFamily(0,0,k,t,0,G),D),G[0].v.length+1,raw=>{
   const XY=mergeFamily(G,raw),[a,r]=XY,c=coset([a,{c:mod(r.c-2*a.c),v:r.v.map((x,j)=>x-2*a.v[j])}],D);
   if(!openBox(c,[0,0],last,D)||forbidden(c.F,[[[1,0],0],[[1,0],-D/6],[[0,1],0]]))return;
   const u=coset(XY,D);next.set(u.key,u.F);});nodes+=out.nodes;}
  F=[...next.values()];thirdSteps.push({t,nodes,left:F.length});
 }
 if(!options.triangleFree&&!(F.length===1&&F[0].every((p,j)=>p.v.length===0&&p.c===[D/12,D/4][j])))throw Error('unresolved finite triangle');
 return {singles,pairs,triangles,thirdSteps,fixed:options.triangleFree?[]:F,divisors:[...pivot].sort((a,b)=>a-b),calls};
}