#!/usr/bin/env node
"use strict";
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
function verifyFiveExchange(profiles,old,projection){
 const a=[321,405,436,435,405,321,436,405,945,1100,810,1101,945,810,135,290],D=9300,ALL=65535,V=Array.from({length:16},(_,i)=>i),I=3008,j=12,ck=(t,s)=>{if(!t)throw Error(s);},bits=m=>V.filter(i=>(m>>i)&1);
 const N=V.map(i=>V.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0)),E=V.flatMap(i=>V.filter(j=>i<j&&literalAdj(i,j)).map(j=>[i,j]));
 const M=new Int32Array(65536),nbr=new Uint16Array(65536),pc=new Uint8Array(65536),C=[],ind=[];
 for(let m=1;m<=ALL;m++){const b=m&-m,i=31-Math.clz32(b),u=m^b;M[m]=M[u]+a[i];nbr[m]=nbr[u]|N[i];pc[m]=pc[u]+1;
 if(!(m&nbr[m]))ind.push(m);if(pc[m]===5&&bits(m).every(i=>pc[N[i]&m]===2))C.push(m);}
 const Q=v=>E.reduce((s,[i,j])=>s+2*v[i]*v[j],0),P=v=>Q(v)+Q(a.map((w,i)=>w-v[i]));
 ck(M[ALL]===D&&a.every(x=>x>0&&5*x<D)&&2*M[255]<=D&&M[38144]<=M[27136],"mass, core, balance");
 const alpha=Math.max(...ind.map(s=>M[s])),deg=Math.max(...N.map(s=>M[s]));ck(E.length===41&&C.length===158&&ind.length===442&&5*alpha<2*D&&500*deg>171*D&&25*Q(a)>4*D*D,"hard linear domain");
 const pro=Math.max(...ind.map(m=>M[ALL^(m|nbr[m])]*(10*M[m]-D))),mcap=Math.max(...ind.filter(m=>50*M[m]>=11*D).map(m=>M[m]+M[ALL^(m|nbr[m])]));
 ck(25*pro<10*D*D&&2*mcap<D,"independent base product or Mantel");
 const mins=Math.min(...C.map(c=>{const bad=V.reduce((n,k)=>n+(pc[N[k]&c]<=1?1<<k:0),0);return 13*M[bad]+6*M[ALL^(c|bad)];}));ck(5*mins>2*D,"literal C5 regions");
 const caps=[[[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],15],[[1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1],61],[[3,9,3,3,9,3,9,9,15,15,18,15,15,18,3,3],146]];ck(caps.every(([u,d])=>V.some(i=>d*a[i]>D*u[i])),"uniform-coordinate caps");
 function hom(S){const co=Array(16).fill(-1);function go(rest){if(!rest)return true;let i=-1,op=[],size=6;for(const h of bits(rest)){const t=[0,1,2,3,4].filter(v=>bits(N[h]&S).every(k=>co[k]<0||[1,4].includes((co[k]-v+5)%5)));if(!t.length)return false;if(t.length<size){size=t.length;i=h;op=t;}}for(const t of op){co[i]=t;if(go(rest^(1<<i)))return true;}co[i]=-1;return false;}if(!S)return true;let b=S&-S;co[31-Math.clz32(b)]=0;return go(S^b);}
 let deleted=1e6,homSupport=null,domTest=0;for(let m=0;m<=ALL;m++)if(M[m]<=1785){domTest++;if(M[m]<deleted&&hom(ALL^m)){deleted=M[m];homSupport=ALL^m;}}
 ck(deleted===1785&&300*deleted>D,"homomorphic deletion region");
 const rr=D/2-M[I],s=a.map((w,k)=>k===j?rr:(I>>k&1)*w),y=s.map((v,k)=>2*v-a[k]),dy=N.map(m=>bits(m).reduce((z,k)=>z+y[k],0));
 ck(rr===663&&rr<a[j]&&s.reduce((t,v)=>t+v,0)===D/2,"starting feasible half");
 const e=P(s),Pden=D*D;ck(25*e>2*Pden,"high paired metastable energy");
 let minSlack=Infinity,transfers=0;for(const h of V)for(const k of V)if(h!==k){const cap=Math.min(s[h],a[k]-s[k]);if(cap<=0)continue;transfers++;const g=dy[k]-dy[h]-2*((N[h]>>k)&1)*cap;minSlack=Math.min(minSlack,g);}
 ck(minSlack===2,"strict full pairwise endpoint slack");
 const result=[];for(let K=2;K<=5;K++){let any=0,nontriv=0,minDelta=Infinity,sub=0;
 for(let U=1;U<=ALL;U++)if(pc[U]===K){sub++;const free=bits(U),selected=free.reduce((t,k)=>t+s[k],0);
 for(let L=U;;L=(L-1)&U){const r=selected-M[L];for(const b of free)if(!(L>>b&1)&&0<=r&&r<=a[b]){any++;const delta=free.map(k=>(k===b?r:(L>>k&1)*a[k])-s[k]);if(delta.some(v=>v!==0)){nontriv++;
 let g=2*free.reduce((t,k,h)=>t+dy[k]*delta[h],0);for(let h=0;h<K;h++)for(let t=h+1;t<K;t++)if(N[free[h]]>>free[t]&1)g+=4*delta[h]*delta[t];
 minDelta=Math.min(minDelta,g);}}if(!L)break;}}
 ck(minDelta===1128,"strict small-block minimum");result.push({changed_block_size:K,blocks:sub,vertices_with_duplicates:any,nontrivial_vertices_with_duplicates:nontriv,least_nontrivial_increase:minDelta});}
 const U=[3,4,5,9,12,15],delta=[435,405,321,-1100,-351,290],better=s.slice();U.forEach((k,i)=>better[k]+=delta[i]);ck(better.every((v,k)=>0<=v&&v<=a[k])&&better.reduce((t,v)=>t+v,0)===D/2&&P(better)===6306858&&25*P(better)<2*Pden,"six-coordinate escape");
 let bankChecked=null,priorChecked=null,projChecked=null,P4Checked=null;
 if(profiles){ck(profiles.length===62014&&profiles.every(p=>p.some(([m,h])=>1000*M[m]<D*h)),"aggregate profile hit");bankChecked=62014;}
 if(old){ck(old.cells.length===114&&old.cells.every(c=>c.rows.some(row=>row.a.reduce((t,z,k)=>t+BigInt(z)*BigInt(a[k]),0n)>BigInt(row.b)*BigInt(D))),"old cells");priorChecked=114;}
 if(projection){ck(projection.lower.some((v,i)=>1000*a[i]<D*v),"projected region");projChecked=true;}
 const poly=[[0,0],[91,0],[91,13],[85,35],[79,47],[65,65],[47,79],[35,85],[13,91],[0,91]];
 const patterns=enumerateP4EdgeFamily();ck(patterns.length===1152,"P4 shapes");
 for(const v of patterns){const re=D/2-M[v.mask];if(re<0||re>a[v.pivot])continue;const f=m=>M[v.mask&m]+(m>>v.pivot&1)*re,x=325*f(v.p4),z=325*f(v.edge);ck(poly.some(([p,q],k)=>{const [xx,yy]=poly[(k+1)%poly.length];return (xx-p)*(z-D*q)<(yy-q)*(x-D*p);}),"old P4 polygon");}P4Checked=patterns.length;
 return{weights:a,denominator:D,alpha_numerator:alpha,max_degree_numerator:deg,Qw_numerator:Q(a),max_independent_base_product_over_10D2:pro,max_Mantel_capacity_numerator:mcap,min_C5_13e6t_numerator:mins,C5_hom_deletion_numerator:deleted,hom_support:homSupport,deletions_tested:domTest,P4_polygons_rejected:P4Checked,aggregate_profiles_rejected:bankChecked,prior_114_rejected:priorChecked,projected_region_rejected:projChecked,stationary:{I,j,r:rr,paired_energy:[e,Pden],strict_pair_transfers:transfers,minimum_slack_over_D:minSlack},blocks:result,six_coordinate_move:{vertices:U,changes:delta,paired_energy:[P(better),Pden]},all_five_coordinate_restrictions_have_unique_minimum:true,hobs_satisfied:false,global_H1_counterexample:false};
}
if(typeof require!=="undefined"&&require.main===module){const fs=require("fs"),z=require("zlib");const read=p=>!p?null:JSON.parse(p.endsWith(".gz")?z.gunzipSync(fs.readFileSync(p)):fs.readFileSync(p,"utf8"));console.log(JSON.stringify(verifyFiveExchange(...[2,3,4].map(k=>read(process.argv[k]))),null,2));}
