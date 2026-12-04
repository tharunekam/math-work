#!/usr/bin/env node
"use strict";
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}

function verify(d) {
 const assert=(v,e)=>{if(!v)throw Error(e)};
 const V=Array.from({length:16},(_,i)=>i),ALL=65535,B=BigInt(d.denominator),D=BigInt(d.weights_denominator),a=d.weights.map(BigInt);
 const indices=m=>V.filter(i=>m>>i&1),sum=x=>x.reduce((a,b)=>a+b,0n);
 const eq=(k,w)=>assert(k===w,"equality: "+k+" vs "+w);
 const N=V.map(i=>V.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0));
 const E=V.flatMap(i=>V.filter(j=>i<j&&literalAdj(i,j)).map(j=>[i,j]));
 eq(E.length,41);eq(a.reduce((s,x)=>s+x,0n),D);eq(B%D,0n);
 const b=a.map(x=>x*B/D),M=V.map(()=>Array(16).fill(0n));let p=0;
 for(const i of V)for(let j=i;j<16;j++)M[i][j]=M[j][i]=BigInt(d.M_upper_triangle_row_order[p++]);
 eq(p,136);eq(d.M_upper_triangle_row_order.length,136);
 const T=Array(65536).fill(0n),ind=[0],bits=Array.from({length:65536},(_,m)=>indices(m));
 for(let m=1;m<=ALL;m++){const t=m&-m;T[m]=T[m^t]+b[31-Math.clz32(t)];if(bits[m].every(i=>!(m&N[i])))ind.push(m);}
 const maxind=ind.filter(m=>V.every(i=>(m>>i&1)||(m&N[i])));
 eq(maxind.length,30);eq(ind.length,443);
 const mx=xs=>xs.reduce((x,y)=>x>y?x:y),alpha=mx(ind.map(m=>T[m])),degree=mx(N.map(m=>T[m]));
 assert(5n*alpha<2n*B && 40000n*degree>13601n*B && 80n*mx(b)<17n*B && 2n*T[255]<=B && T[38144]<=T[27136],"literal weights");
 assert(25n*sum(E.map(([i,j])=>2n*b[i]*b[j]))>4n*B*B,"literal weighted ordered density");
 let n=0;
 function check(z,desc){assert(z,desc);n++}
 for(const i of V){
   eq(sum(M[i]),b[i]);
   for(let j=i;j<16;j++) {
     check(M[i][j]>=0n,"moment sign");
     check(80n*M[i][j]<=17n*(b[i]<b[j]?b[i]:b[j]),"upper cap on both factors");
     check(289n*B+6400n*M[i][j]>=1360n*(b[i]+b[j]),"lifted cap product");
   }
   for(const h of [1n,2n,3n,4n])check(400n*M[i][i]+h*h*B>=40n*h*b[i],"diagonal tangent");
   for(const I of maxind)check(5n*sum(bits[I].map(j=>M[i][j]))<=2n*b[i],"maximal independent multiplier");
   check(2n*sum(bits[255].map(j=>M[i][j]))<=b[i],"core multiplier");
   check(sum(bits[38144].map(j=>M[i][j]))<=sum(bits[27136].map(j=>M[i][j])),"balance multiplier");
 }
 check(50n*sum(E.map(([i,j])=>M[i][j]))>4n*B,"strict ordered density");
 eq(n,985);
 // Direct lifted formula. For K=I intersect N(j), Q is 2*M(E(I))+w(K)-2*M(K,I).
 const Ienergy=bits.map((S,m)=>sum(E.filter(([u,v])=>(m>>u&1)&&(m>>v&1)).map(([u,v])=>2n*M[u][v])));
 function energy(I,j){const K=I&N[j];return Ienergy[I]+T[K]-2n*sum(bits[K].map(u=>sum(bits[I].map(v=>M[u][v]))));}
 let count=0,minOne=null,minTwo=null;
 for(let I=0;I<=ALL;I++) if(2n*T[I]<=B)for(const j of V){
   if((I>>j&1)||2n*(T[I]+b[j])<B)continue;
   count++;
   const x=energy(I,j),pair=x+energy(ALL^(I|1<<j),j);
   assert(25n*x>B&&25n*pair>2n*B,"failed mask "+I+" pivot "+j);
   if(minOne===null||x<minOne)minOne=x;
   if(minTwo===null||pair<minTwo)minTwo=pair;
 }
 eq(count,78660);eq(count,d.eligible_directed_mask_pivots);
 for(const [t,e]of [[d.min_single,minOne],[d.min_paired,minTwo]])eq(BigInt(t[0][0]),e);
 function verifyAttainer(t,paired){
   const [n,I,j]=t[0];assert(!(I>>j&1)&&2n*T[I]<=B&&B<=2n*(T[I]+b[j]),"invalid attainer");
   eq(energy(I,j)+(paired?energy(ALL^(I|1<<j),j):0n),BigInt(n));
 }
 verifyAttainer(d.min_single,false);verifyAttainer(d.min_paired,true);
 return {base_inequalities:n,row_equalities:16,eligible:count,one_num:String(minOne),pair_num:String(minTwo),den:String(B),e0_minus_e1_psd_test_num:String(M[0][0]+M[1][1]-2n*M[0][1])};
}

function verifyAllFixedMultipliers(o){
 const a=o.weights.map(Number),D=o.weights_denominator,B=o.denominator,V=Array.from({length:16},(_,i)=>i),ALL=65535,half=D/2;
 function check(h,s){if(!h)throw Error(s);}
 check(Number.isSafeInteger(half)&&a.every(k=>Number.isInteger(k)&&k>0),"positive rational mean and even denominator");
 const Z=V.map(()=>new Int32Array(16)),H=V.map(()=>new Int32Array(16)),E=V.map(()=>new Int32Array(16));
 let ix=0;for(const i of V)for(let j=i;j<16;j++){const z=o.M_upper_triangle_row_order[ix++],ed=literalAdj(i,j)?1:0;
 check(Number.isSafeInteger(z)&&z>=0&&z<100000,"moment input bound");Z[i][j]=Z[j][i]=z;E[i][j]=E[j][i]=ed*z;H[i][j]=H[j][i]=(25*ed-4)*z;}
 check(ix===136&&V.every(i=>V.reduce((s,j)=>s+Z[i][j],0)*D===B*a[i]),"all marginal equalities");
 const mass=new Int32Array(65536),hm=V.map(()=>new Int32Array(65536)),em=V.map(()=>new Int32Array(65536)),hq=new Int32Array(65536),eq=new Int32Array(65536);
 for(let m=1;m<=ALL;m++){const b=m&-m,j=31-Math.clz32(b),r=m^b;mass[m]=mass[r]+a[j];for(const k of V){hm[k][m]=hm[k][r]+H[k][j];em[k][m]=em[k][r]+E[k][j];}hq[m]=hq[r]+2*hm[j][r]+H[j][j];eq[m]=eq[r]+2*em[j][r];}
 const h=(i,j)=>BigInt(H[i][j]),aa=i=>BigInt(a[i]),bb=BigInt(B);
 function pct(old,num,den,tag){return old==null||num*old.den<old.num*den?{num,den,...tag}:old;}
 let raw=null,normalized=null,cv=0;
 for(let I=0;I<=ALL;I++){const re=half-mass[I];if(re<0)continue;for(const j of V){if(I>>j&1||re>a[j])continue;cv++;
 const b=aa(j),r=BigInt(re),q=b*BigInt(eq[I])+2n*r*BigInt(em[j][I]);
 raw=pct(raw,q,bb*b,{I,j,r:re,full:a[j]});
 const gap=b*b*BigInt(hq[I])+2n*b*r*BigInt(hm[j][I])+r*r*h(j,j);
 normalized=pct(normalized,gap,bb*b*b,{I,free:[j],position:[String(r)+"/"+String(b)]});}}
 check(cv===78660&&25n*raw.num>raw.den,"threshold-1 constant-multiplier minimum");
 const edge=V.map(()=>0);for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if(h(i,i)*aa(j)**2n+h(j,j)*aa(i)**2n-2n*h(i,j)*aa(i)*aa(j)>0n){edge[i]|=1<<j;edge[j]|=1<<i;}
 const cliques=[];for(let C=1;C<=ALL;C++){const xs=V.filter(i=>C>>i&1);if(xs.length>=2&&xs.every(i=>(C&edge[i])===(C^(1<<i))))cliques.push({C,xs});}
 let interior=0,faceCount=0,positiveHess=0,nonPD=0;
 for(const {C,xs} of cliques){check(xs.length<=3,"higher clique needs general adjugate");const b=xs.at(-1),a0=aa(b),fr=xs.slice(0,-1),G=fr.map(i=>fr.map(j=>a0*a0*h(i,j)-a0*(aa(j)*h(i,b)+aa(i)*h(j,b))+aa(i)*aa(j)*h(b,b)));
 let det,adj;if(fr.length===1){det=G[0][0];adj=[[1n]];}else{det=G[0][0]*G[1][1]-G[0][1]**2n;adj=[[G[1][1],-G[0][1]],[-G[0][1],G[0][0]]];}
 if(det<=0n||G[0][0]<=0n){nonPD++;continue;}positiveHess++;const avail=ALL^C;
 for(let I=avail;;I=(I-1)&avail){const rr=half-mass[I];if(rr>0&&rr<mass[C]){faceCount++;const r=BigInt(rr),HB=BigInt(hm[b][I]),ell=fr.map(i=>a0*a0*BigInt(hm[i][I])+a0*r*h(i,b)-aa(i)*a0*HB-aa(i)*r*h(b,b));
 const ys=fr.map((_,k)=>-ell.reduce((s,v,l)=>s+adj[k][l]*v,0n)),y0=r*det-fr.reduce((s,i,k)=>s+aa(i)*ys[k],0n);
 if(ys.every(v=>v>0n&&v<det)&&y0>0n&&y0<a0*det){interior++;const cc=a0*a0*BigInt(hq[I])+2n*a0*r*HB+r*r*h(b,b),F=cc*det+ys.reduce((s,v,k)=>s+v*ell[k],0n);
 normalized=pct(normalized,F,bb*det*a0*a0,{I,free:xs,position:[...ys.map(y=>String(y)+"/"+String(det)),String(y0)+"/"+String(a0*det)]});}
 }if(I===0)break;}}
 return{eligible_vertices:cv,threshold_one_minimum:raw,positive_curvature_pairs:edge.reduce((s,m)=>s+V.filter(i=>m>>i&1).length,0)/2,cliques_at_least_two:cliques.length,max_clique_size:Math.max(...cliques.map(x=>x.xs.length)),positive_definite_cliques:positiveHess,discarded_non_PD_cliques:nonPD,admissible_higher_faces:faceCount,interior_stationary_minima:interior,normalized_minimum_gap:normalized,all_normalized_pass:normalized.num>0n};
}
function jointVerification(data){
 const a=verify(data),b=verifyAllFixedMultipliers(data);if(!b.all_normalized_pass)throw Error("a normalized multiplier separates");
 return{format:"vega-fixed-mean-two-continuum-multiplier-primal-receipt-v1",ordinary:a,all_multipliers:b,PSD_required:false,rank_one_claimed:false,global_Vega_target_proved:false};
}
if(typeof require!=="undefined"&&require.main===module){const d=JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"));console.log(JSON.stringify(jointVerification(d),(_,v)=>typeof v==="bigint"?v.toString():v,2));}
