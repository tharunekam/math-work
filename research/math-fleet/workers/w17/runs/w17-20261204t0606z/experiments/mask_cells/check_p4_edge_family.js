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
function verifyP4Family(){
 const patterns=enumerateP4EdgeFamily(),P=[[0n,0n],[91n,0n],[91n,13n],[85n,35n],[79n,47n],[65n,65n],[47n,79n],[35n,85n],[13n,91n],[0n,91n]];
 let B=0;for(let i=1;i<P.length-1;i++)for(const a of [P[0],P[i],P[i+1]])for(const b of [P[0],P[i],P[i+1]]){if(8450n-a[0]*b[0]-a[1]*b[1]<0n)throw Error("negative Bernstein coefficient");B++;}
 return{vertices:16,all_support_masks:65536,P4_plus_edge_supports:new Set(patterns.map(p=>p.support)).size,mask_pivot_choices:patterns.length,fan_triangles:8,nonnegative_Bernstein_entries:B,global_cover:false,statement:"For any recorded support/pivot with feasible half, (a,b) = masses in the P4 and disjoint edge. If (a,b) is in the stated 10-vertex polygon /325, the ordered energy is <=1/25. The exact graph identity and the convex fan proof are common to all relabelings."};
}
process.stdout.write(JSON.stringify(verifyP4Family(),null,2)+"\n");
