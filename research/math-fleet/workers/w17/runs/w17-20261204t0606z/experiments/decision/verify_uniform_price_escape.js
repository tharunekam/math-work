#!/usr/bin/env node
"use strict";
// Exact escape from every uniform-price independent-filler cutoff, on the literal Vega graph.
// Optional argv[2]: combined 114 mask certificate JSON, git blob 93bbaf3d12cb058ceeeb0d515b38034bee49466f.
// Optional argv[3]: projected three-mask JSON, git blob 3e2c45df9d41776c5f0dce3c96d21c2a55678815.
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}
function enumerateP4EdgeFamily(){
 const ix=Array.from({length:16},(_,i)=>i),nb=ix.map(i=>ix.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0)),out=[];
 for(let S=1;S<65536;S++){let rest=S;const comp=[];
 while(rest){let wave=rest&-rest,m=0;rest^=wave;while(wave){m|=wave;let edge=0,t=wave;while(t){const b=t&-t,i=31-Math.clz32(b);t^=b;edge|=nb[i];}wave=edge&rest;rest^=wave;}if(m&(m-1))comp.push({m,V:ix.filter(i=>m>>i&1)});}
 if(comp.length!==2)continue;comp.sort((x,y)=>y.V.length-x.V.length);const [A,B]=comp;if(A.V.length!==4||B.V.length!==2)continue;
 const d=A.V.map(i=>A.V.filter(k=>literalAdj(i,k)).length).sort((a,b)=>a-b);if(d.join(",")!=="1,1,2,2")continue;
 const ends=A.V.filter(i=>A.V.filter(k=>literalAdj(i,k)).length===1),a=ends[0],b=A.V.find(i=>literalAdj(a,i)),c=A.V.find(i=>i!==a&&literalAdj(b,i)),e=ends[1],[h,k]=B.V;
 if(!literalAdj(c,e)||!literalAdj(h,k))throw Error("component ordering");
 // Independent exact coefficient check for the P4 and disjoint edge motif.
 const selected=ix.filter(i=>S>>i&1),actual=selected.flatMap(i=>selected.filter(j=>i<j&&literalAdj(i,j)).map(j=>i+":"+j)).sort();
 const shape=[[a,b],[b,c],[c,e],[h,k]].map(([i,j])=>Math.min(i,j)+":"+Math.max(i,j)).sort();
 if(actual.join(",")!==shape.join(","))throw Error("unexpected induced edge");
 const unit=i=>ix.map(k=>k===i?1n:0n),L=ix.map(i=>[a,c].includes(i)?1n:0n),R=ix.map(i=>[b,e].includes(i)?1n:0n),p=Array(256).fill(0n);
 const add=(u,v)=>u.map((x,i)=>x+v[i]),sub=(u,v)=>u.map((x,i)=>x-v[i]),prod=(u,v,co)=>{for(let i=0;i<16;i++)for(let j=0;j<16;j++)p[Math.min(i,j)*16+Math.max(i,j)]+=co*u[i]*v[j];};
 prod(add(L,R),add(L,R),1n);prod(add(unit(h),unit(k)),add(unit(h),unit(k)),1n);
 for(const h of shape){const[i,j]=h.split(":").map(Number);prod(unit(i),unit(j),-4n);}
 prod(sub(L,R),sub(L,R),-1n);prod(sub(unit(h),unit(k)),sub(unit(h),unit(k)),-1n);prod(unit(a),unit(e),-4n);
 if(p.some(x=>x!==0n))throw Error("motif square certificate");
 for(const j of selected)out.push({support:S,mask:S^(1<<j),pivot:j,p4:A.m,edge:B.m,chain:[a,b,c,e],edgePair:[h,k]});
 }
 return out;
}

function verifyUniformEscape(prior,projected){
 const a=[5,15,201,15,15,98,201,15,35,35,30,128,221,216,5,5].map(BigInt),d=1240n; 
 const X=Array.from({length:16},(_,i)=>i), N=65536, full=N-1;
 const nb=X.map(i=>X.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0)),edges=X.flatMap(i=>X.filter(j=>i<j&&literalAdj(i,j)).map(j=>[i,j]));
 function chk(h,msg){if(!h)throw Error(msg);}
 function max(x){return x.reduce((s,z)=>z>s?z:s);}
 function min(x){return x.reduce((s,z)=>z<s?z:s);}
 const M=Array(N).fill(0n),independent=new Uint8Array(N),ind=[];independent[0]=1;ind.push(0);
 for(let m=1;m<N;m++){const b=m&-m,j=31-Math.clz32(b),r=m^b;M[m]=M[r]+a[j];if(independent[r]&&!(r&nb[j])){independent[m]=1;ind.push(m);}}
 chk(M[full]===d&&a.every(x=>x>0n)&&edges.length===41&&ind.length===443,"finite graph");
 const deg=max(nb.map(m=>M[m])),alpha=max(ind.map(m=>M[m])),Q=x=>edges.reduce((s,[i,j])=>s+2n*x[i]*x[j],0n);
 chk(5n*alpha<2n*d&&40000n*deg>13601n*d&&80n*max(a)<17n*d&&2n*M[255]<=d&&M[38144]<=M[27136]&&25n*Q(a)>4n*d*d,"linear H1 region");
 let all=0,eligible=0,best=null,bestPair=null,crossBest=null,actualBest=null;
 for(const I of ind)for(const J of ind){
  if(!I||!J||(I&J))continue;all++;const r=d-2n*M[I];if(r<0n||2n*M[J]<r)continue;eligible++;
  const prices=X.filter(j=>(J>>j)&1).map(j=>M[I&nb[j]]);
  const p=max(prices),cost=r*p,cross=X.reduce((s,j)=>s+((J>>j)&1? a[j]*M[I&nb[j]]:0n),0n);
  if(best===null||cost<best){best=cost;bestPair={I,J,mI:M[I],mJ:M[J],residualTwice:r,maxPrice:p};crossBest=cross;}
  const num=r*cross,den=M[J]*d*d;if(!actualBest||num*actualBest.den<actualBest.num*den)actualBest={I,J,num,den};
 }
 chk(all===100480&&25n*best>d*d,"universal strongest-cutoff escape");
 const ordCross=bestPair.residualTwice*crossBest,ordDen=M[bestPair.J]*d*d;
 chk(25n*ordCross<ordDen,"actual weighted mix sharpens max bound");
 const C=[];for(let m=1;m<N;m++){
  const v=X.filter(i=>m>>i&1);if(v.length!==5||!v.every(i=>v.filter(j=>literalAdj(i,j)).length===2))continue;
  const bad=X.reduce((s,i)=>s+(v.filter(j=>literalAdj(i,j)).length<=1?1<<i:0),0),twin=full^(m|bad);
  chk(!(m&bad)&&X.filter(i=>twin>>i&1).every(i=>v.filter(j=>literalAdj(i,j)).length===2),"cycle classes");
  C.push({e:M[bad],t:M[twin]});
 }
 const e=min(C.map(c=>c.e)),criterion=min(C.map(c=>31n*c.e+30n*c.t));
 chk(C.length===158&&300n*e>d&&criterion>2n*d,"cycle region");
 const A=[ [0,0],[91,0],[91,13],[85,35],[79,47],[65,65],[47,79],[35,85],[13,91],[0,91] ].map(t=>t.map(BigInt));
 function pick(I,j){let r=d/2n-M[I];if(r<0n||r>a[j]||I>>j&1)return null;return X.map(i=>i===j?r:(I>>i&1)?a[i]:0n);}
 function inside(p){const x=pick(p.mask,p.pivot);if(!x)return false;const mass=m=>x.reduce((s,z,i)=>s+((m>>i&1)?z:0n),0n),u=325n*mass(p.p4),v=325n*mass(p.edge);
  return A.every(([x,y],k)=>{const [xx,yy]=A[(k+1)%A.length];return(xx-x)*(v-d*y)>=(yy-y)*(u-d*x);});
 }
 const patterns=enumerateP4EdgeFamily();chk(patterns.length===1152&&patterns.every(p=>!inside(p)),"P4 regional escape");
 const wmask=25663,j=11,x=pick(wmask,j),q1=Q(x),q2=Q(a.map((z,i)=>z-x[i]));
 chk(x.reduce((s,z)=>s+z,0n)===d/2n&&25n*(q1+q2)<2n*d*d,"hobs fails, actual mask valid");
 let priorChecked=null,projectionChecked=null;
 if(prior){chk(prior.cells.length===114&&prior.cells.every(c=>c.rows.some(row=>row.a.reduce((s,v,i)=>s+BigInt(v)*a[i],0n)>BigInt(row.b)*d)),"prior mask cells");priorChecked=114;}
 if(projected){chk(projected.lower.length===16&&projected.lower.some((v,i)=>1000n*a[i]<BigInt(v)*d),"outside projected three-mask lower region");projectionChecked=true;}
 return{format:"w17-uniform-independent-filler-global-escape-v1",numerators:a,denominator:d,edges:edges.length,independent_sets:ind.length,disjoint_nonempty_orientations:all,feasible_orientations:eligible,best_max_price_pair:bestPair,min_max_price_score:[best,d*d],strict_margin_numerator_over_25d2:25n*best-d*d,actual_proportional_Q_same_pair:[ordCross,ordDen],best_actual_proportional_Q:actualBest,max_degree:deg,max_independent_mass:alpha,core:M[255],rightA:M[38144],rightB:M[27136],Qw:[Q(a),d*d],literal_induced_cycles:C.length,min_bad_mass:[e,d],min_31e_plus_30tau:[criterion,d],P4_polygons_ruled_out:patterns.length,prior_cells_ruled_out:priorChecked,projected_three_mask_ruled_out:projectionChecked,paired_witness:{I:wmask,j,r:x[j],energies:[q1,q2],denominator:d*d},full_target_counterexample:false,lean_verified:false};
}
if(typeof require!=="undefined"&&typeof process!=="undefined"){const fs=require("fs"),read=p=>p?JSON.parse(fs.readFileSync(p,"utf8")):null;console.log(JSON.stringify(verifyUniformEscape(read(process.argv[2]),read(process.argv[3])),(_,v)=>typeof v==="bigint"?v.toString():v,2));}
