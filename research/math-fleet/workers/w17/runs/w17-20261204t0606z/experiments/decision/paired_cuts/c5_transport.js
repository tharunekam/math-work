#!/usr/bin/env node
"use strict";
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}
function verifyC5Transport(){
 const V=Array.from({length:16},(_,i)=>i),A=V.map(i=>V.map(j=>+literalAdj(i,j))),E=V.flatMap(i=>V.filter(j=>i<j&&A[i][j]).map(j=>[i,j])),C=[];
 const ck=(h,s)=>{if(!h)throw Error(s)},bit=(m,i)=>(m>>i)&1,verts=m=>V.filter(i=>bit(m,i)),B=(x,y)=>E.reduce((s,[i,j])=>s+x[i]*y[j]+x[j]*y[i],0);
 for(let m=0;m<65536;m++){const v=verts(m);if(v.length===5&&v.every(i=>v.filter(j=>A[i][j]).length===2))C.push(m);}
 ck(C.length===158&&E.length===41,"C5s");
 const ca=C.map(m=>{const vv=verts(m),opts=[];let min=50;
 for(const j of vv)for(const i of vv)for(const k of vv)if(i<k&&i!==j&&k!==j){const I=(1<<i)|(1<<k),x=V.map(h=>h===j?1:2*bit(I,h)),t=V.map(h=>2*bit(m,h)-x[h]),q=B(x,x),qc=B(t,t);ck(q===qc,"C5 regularity");min=Math.min(min,q);if(q===4)opts.push({I,j,x,t});}
 ck(min===4&&opts.length===10,"endpoint vertex optimum");for(const p of opts)for(const q of opts){const diff=V.filter(i=>p.x[i]!==q.x[i]);ck(diff.length!==2||A[diff[0]][diff[1]],"flat optimum edge");}
 return opts;});
 const Q=ca.map(v=>v.map(p=>({x:V.map(i=>V.reduce((s,j)=>s+A[i][j]*p.x[j],0)),t:V.map(i=>V.reduce((s,j)=>s+A[i][j]*p.t[j],0))}))),cost=(i,u,j,v)=>{let a=0,b=0;for(const k of V){a+=Q[i][u].x[k]*ca[j][v].x[k];b+=Q[i][u].t[k]*ca[j][v].t[k];}return[a,a+b];};
 const cycle=[45584,9096,42560,44096,14402,43266,35585,3593,39432],ids=cycle.map(m=>C.indexOf(m));ck(ids.every(i=>i>=0),"rigid cycle supports");
 ck(cycle.every(m=>verts(m&255).length<=2&&verts(m&38144).length<=verts(m&27136).length),"extremes pass core and balance");
 const maps=[];let hol=Array.from({length:10},(_,i)=>i);
 for(let k=0;k<9;k++){const i=ids[k],j=ids[(k+1)%9],f=[];for(let u=0;u<10;u++){const ok=[];for(let v=0;v<10;v++){const [a,b]=cost(i,u,j,v);ck(a>=4&&b>=8&&(a===4)===(b===8),"forced interaction");if(a===4)ok.push(v);}ck(ok.length===1,"unique continuation");f.push(ok[0]);}ck(new Set(f).size===10,"bijection");hol=hol.map(x=>f[x]);maps.push(f);}
 ck(hol.every((v,i)=>v!==i),"inconsistent rigid cycle");
 // Full row rank modulo 101 proves real affine independence because all rows have sum five.
 const mat=cycle.map(m=>V.map(i=>bit(m,i))),p=101;let rank=0;
 for(let j=0;j<16&&rank<9;j++){const k=mat.findIndex((v,i)=>i>=rank&&v[j]%p!==0);if(k<0)continue;[mat[k],mat[rank]]=[mat[rank],mat[k]];const z=mat[rank][j];for(let i=rank+1;i<9;i++){const y=mat[i][j];for(let s=j;s<16;s++)mat[i][s]=((z*mat[i][s]-y*mat[rank][s])%p+p)%p;}rank++;}ck(rank===9,"affine independence");
 const tri=[7696,9096,22788].map(m=>C.indexOf(m)),selection=[[2,[[1040,11],[264,13],[2304,14]]],[10,[[2064,9],[8200,9],[16388,11]]],[21,[[2064,10],[264,13],[2304,14]]]];
 const pairs=[[0,1],[0,2],[1,2]],sum=[0,0,0];let deterministic=0;
 for(let u=0;u<10;u++)for(let v=0;v<10;v++)for(let w=0;w<10;w++){const y=[u,v,w];if(pairs.every(([a,b])=>cost(tri[a],y[a],tri[b],y[b])[1]<=8))deterministic++;}
 ck(deterministic===0,"triangle direct obstruction");for(const [wt,as] of selection){const y=as.map(([I,j],t)=>ca[tri[t]].findIndex(o=>o.I===I&&o.j===j));ck(y.every(v=>v>=0),"mixture choices");pairs.forEach(([a,b],h)=>sum[h]+=wt*cost(tri[a],y[a],tri[b],y[b])[1]);}ck(sum.every(v=>v===250),"averaged triangle certificate");
 const oneMin={},pairMin={};let stiff=0,indFail=0;for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++){let mo=80,mp=80,tot=0,totp=0,pairEq=true;for(let u=0;u<10;u++)for(let v=0;v<10;v++){const [a,b]=cost(i,u,j,v);mo=Math.min(mo,a);mp=Math.min(mp,b);tot+=a;totp+=b;pairEq=pairEq&&((a===4)===(b===8));}
 oneMin[mo]=(oneMin[mo]||0)+1;pairMin[mp]=(pairMin[mp]||0)+1;ck((mo===4)===(mp===8),"same rigid pair set");if(mo===4){ck(pairEq,"same rigid labels");stiff++;}ck((tot>400)===(totp>800),"uniform label comparison");if(tot>400)indFail++;}
 return{all_C5_extremes:C.length,core_balance_extremes:C.filter(m=>verts(m&255).length<=2&&verts(m&38144).length<=verts(m&27136).length).length,one_sided_min_cross_histogram:oneMin,paired_min_cross_histogram:pairMin,rigid_pairs:stiff,independent_uniform_failing_pairs:indFail,cycle_masks:cycle,rigid_bijections:maps,holonomy:hol,rank_mod_101:rank,global_one_sided_portfolio:false,global_paired_portfolio:false,three_vertex_triangle:{masks:[7696,9096,22788],compatible_deterministic_triples:deterministic,random_portfolio:selection,weights_denominator:33,paired_cross_scores_over_3300:sum},Vega_target_disproved:false};
}
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verifyC5Transport(),null,2));
