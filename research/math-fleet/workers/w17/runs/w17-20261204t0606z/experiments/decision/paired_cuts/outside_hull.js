#!/usr/bin/env node
"use strict";
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}

function verifyEscape(profiles){
 const a=[32,12,52,1,293,14,1,205,35,367,50,106,143,228,72,389],D=2000;
 const ck=(x,s)=>{if(!x)throw Error(s)};
 const V=Array.from({length:16},(_,i)=>i),ALL=65535,bits=m=>V.filter(v=>m>>v&1);
 const N=V.map(i=>V.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0)),E=V.flatMap(i=>V.filter(j=>j>i&&literalAdj(i,j)).map(j=>[i,j]));
 const mass=new Int32Array(65536),pc=new Uint8Array(65536),neighbors=new Uint16Array(65536),internal=new Int32Array(65536),cy=[],ind=[];
 for(let s=1;s<=ALL;s++){
  const k=s&-s,i=31-Math.clz32(k),r=s^k;
  pc[s]=1+pc[r];neighbors[s]=neighbors[r]|N[i];mass[s]=mass[r]+a[i];
  internal[s]=internal[r]+2*a[i]*mass[r&N[i]];
  if(!(s&neighbors[s]))ind.push(s);
  if(pc[s]===5&&bits(s).every(j=>pc[s&N[j]]===2))cy.push(s);
 }
 ck(E.length===41&&cy.length===158&&ind.length===442,"literal graph");
 ck(mass[ALL]===D&&a.every(t=>0<t&&5*t<D),"normalization/coordinates");
 const maxI=Math.max(...ind.map(s=>mass[s])),deg=Math.max(...N.map(s=>mass[s])),Q=internal[ALL];
 ck(5*maxI<2*D&&500*deg>171*D&&2*mass[255]<=D&&mass[38144]<=mass[27136]&&25*Q>4*D*D,"initial hypotheses");
 let maxP=-Infinity,atP=0,maxMantel=0,atM=0;
 for(const I of ind){
  const T=ALL^(I|neighbors[I]),m=mass[I],t=mass[T],p=t*(10*m-D);
  if(p>maxP){maxP=p;atP=I}
  if(50*m>=11*D&&m+t>maxMantel){maxMantel=m+t;atM=I}
 }
 ck(25*maxP<10*D*D&&2*maxMantel<D,"independent-base product or Mantel");
 let c5s=Infinity;
 for(const C of cy){
  const bad=V.reduce((t,i)=>t+(pc[N[i]&C]<=1?1<<i:0),0),extra=ALL^(bad|C),z=13*mass[bad]+6*mass[extra];
  c5s=Math.min(c5s,z);
  ck(5*z>2*D&&(20*(D-mass[C])>D||bits(C).some(i=>50*a[i]<9*D)),"literal C5 alternative");
 }
 const caps=[[[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],15],
 [[1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1],61],[[3,9,3,3,9,3,9,9,15,15,18,15,15,18,3,3],146]];
 for(const [u,d]of caps)ck(V.some(i=>d*a[i]>D*u[i]),"cap region");
 const floor=[0,5,5,5,5,129,5,5,161,161,21,27,161,155,0,0],up={10:42,12:182,13:176,14:16,15:16};
 ck(V.some(i=>1000*a[i]<D*floor[i])||Object.keys(up).some(i=>1000*a[i]>D*up[i]),"five-cap region");
 // Independently check exact C5-homomorphism deletion distance, without trusting a catalog.
 function hom(S){
  const colors=Array(16).fill(-1);
  function go(rest){
   if(!rest)return true;
   let i=-1,options=[],size=6;
   for(const u of bits(rest)){
    const opts=[0,1,2,3,4].filter(c=>bits(N[u]&S).every(j=>colors[j]===-1||[1,4].includes((c-colors[j]+5)%5)));
    if(opts.length<size){i=u;size=opts.length;options=opts;if(!size)return false;}
   }
   for(const c of options){colors[i]=c;if(go(rest^(1<<i)))return true;}
   colors[i]=-1;return false;
  }
  if(!S)return true;
  const b=S&-S;colors[31-Math.clz32(b)]=0;return go(S^b);
 }
 let deletion=D,c5support=0,tested=0;
 for(let del=0;del<=ALL;del++)if(mass[del]<=138){tested++;if(hom(ALL^del)&&mass[del]<deletion){deletion=mass[del];c5support=ALL^del;}}
 ck(deletion===138,"exact deletion distance");
 ck(profiles.length===62014,"profile count");
 let hits=0;for(const p of profiles)if(p.every(([m,h])=>1000*mass[m]>=D*h))hits++;
 ck(hits===0,"capacity already covered");
 ck(cy.every(c=>2*((c>>15)&1)<=pc[c&N[15]])&&2*a[15]>mass[N[15]],"C5 hull separation");
 let single=Infinity,pair=Infinity,sx,px,eligible=0,low=0,lowpair=0;
 for(let I=0;I<=ALL;I++)if(2*mass[I]<=D)for(const j of V)if(!(I>>j&1)&&D<=2*(mass[I]+a[j])){
  eligible++;const J=ALL^(I|1<<j),r=D/2-mass[I];
  const x=internal[I]+2*r*mass[N[j]&I],y=internal[J]+2*(a[j]-r)*mass[N[j]&J];
  if(25*x<=D*D)low++;if(25*(x+y)<=2*D*D)lowpair++;
  if(x<single){single=x;sx=[I,j,r];}if(x+y<pair){pair=x+y;px=[I,j,r];}
 }
 return {D,numerators:a,independent_sets:ind.length,cycles:cy.length,alpha_num:maxI,max_degree_num:deg,
  ordered_density_num_over_D2:Q,independent_product_max_num_over_10D2:maxP,at_product_I:atP,max_Mantel_eligible_capacity_num:maxMantel,at_Mantel_I:atM,
  least_literal_C5_13e_plus_6tau_num:c5s,exact_deletion_num:deletion,best_C5_hom_support:c5support,high_mass_supports_tested:tested,
  profile_count:profiles.length,profile_hits:hits,separator:[15,2*a[15],mass[N[15]]],
  eligible_mask_pivots:eligible,actual_sparse_masks:low,actual_paired_obstruction_violations:lowpair,
  min_ordered_single_num_over_D2:single,single_attainer:sx,min_ordered_pair_num_over_D2:pair,pair_attainer:px};
}
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("fs"),z=require("zlib");console.log(JSON.stringify(verifyEscape(JSON.parse(z.gunzipSync(fs.readFileSync(process.argv[2])))),null,2));
}
