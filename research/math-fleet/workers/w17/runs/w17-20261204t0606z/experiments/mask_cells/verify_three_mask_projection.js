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


function p4Rows(pattern,polygon) {
 const ix=Array.from({length:16},(_,i)=>i),{I,j,a,b}=pattern,im=ix.map(i=>(I>>i)&1);
 const rows=[{v:im.map(x=>2*x),c:1},{v:im.map((x,i)=>-2*x-(i===j?2:0)),c:-1}];
 function comp(m){const z=(m>>j)&1;return{c:z,v:ix.map(i=>2*((m>>i&1)-z*((i===j?1:0)+im[i])))};}
 const f=comp(a),g=comp(b);
 for(let k=0;k<polygon.length;k++){const[x,y]=polygon[k],[X,Y]=polygon[(k+1)%polygon.length],dx=X-x,dy=Y-y;rows.push({v:ix.map(i=>325*(dy*f.v[i]-dx*g.v[i])),c:2*(dy*x-dx*y)-325*(dy*f.c-dx*g.c)});}
 return rows;
}

function verifyProjection(obj,prior) {
 const ix=Array.from({length:16},(_,i)=>i),L=obj.lower.map(BigInt),D=BigInt(obj.denominator),R=D-L.reduce((a,b)=>a+b,0n),U=obj.origin_box.map(v=>v.map(BigInt)),G=obj.matrix.map(row=>row.map(BigInt)),pick=obj.active_columns,ok=(b,s)=>{if(!b)throw Error(s);},edges=[];
 for(const i of ix)for(let j=i+1;j<16;j++)if(literalAdj(i,j))edges.push([i,j]);ok(D===1000n&&R===341n&&L.every((x,i)=>x>=0n&&x<=U[i][0]),"invalid shift");
 const mass=(a,m)=>ix.reduce((s,i)=>s+(m>>i&1?a[i]:0n),0n),V=ix.map(k=>L.map((x,i)=>x+(i===k?R:0n))),maskData=obj.masks.map(q=>{
  const {mask:m,pivot:j}=q,weight=BigInt(q.weight);ok(weight>0n&&j>=0&&j<16&&!(m>>j&1),"mask data");
  return{m,j,weight,F:V.map(v=>{const r=D/2n-mass(v,m);return v.map((x,i)=>m>>i&1?x:i===j?r:0n);})};});
 // G may be nonsymmetric: only its symmetric part contributes to p^T G p.
 for(const i of ix)for(let j=i;j<16;j++){let target=0n;for(const q of maskData){const e=edges.reduce((s,[a,b])=>s+q.F[i][a]*q.F[j][b]+q.F[i][b]*q.F[j][a],0n);target+=q.weight*(D*D/25n-e);}
  ok(G[i][j]+G[j][i]===2n*target,"ordered matrix mismatch");}
 for(const t of ix)ok(pick.some(u=>ix.every(i=>G[i][u]<=G[i][t])),"unproven column dominance");
 function worstBox(c){let a=U.map(row=>row[0]),rem=D-a.reduce((s,x)=>s+x,0n);for(const i of ix.slice().sort((i,j)=>c[i]<c[j]?-1:c[i]>c[j]?1:i-j)){let n=U[i][1]-a[i];if(n>rem)n=rem;a[i]+=n;rem-=n;}ok(rem===0n,"empty box");return ix.reduce((s,i)=>s+c[i]*a[i],0n);}
 let min=null;
 for(const t of pick){const a=ix.map(i=>G[i][t]),v=worstBox(a)-ix.reduce((s,i)=>s+a[i]*L[i],0n);ok(v>=R,"original box lost");if(min===null||v<min)min=v;}
 for(const q of maskData){const im=ix.map(i=>BigInt((q.m>>i)&1)),sm=ix.map(i=>BigInt(((q.m|(1<<q.j))>>i)&1));ok(2n*(-worstBox(im.map(x=>-x)))<=D&&2n*worstBox(sm)>=D,"original box feasibility changed");}
 const P=[[0,0],[91,0],[91,13],[85,35],[79,47],[65,65],[47,79],[35,85],[13,91],[0,91]];
 const p4=enumerateP4EdgeFamily().map(p=>p4Rows({I:p.mask,j:p.pivot,a:p.p4,b:p.edge},P)),nn=ix.map(i=>ix.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0)),ind=[],cycles=[];
 for(let m=0;m<65536;m++){if(edges.every(([i,j])=>(m&((1<<i)|(1<<j)))!==((1<<i)|(1<<j))))ind.push(m);const ids=ix.filter(i=>m>>i&1);if(ids.length===5&&ids.every(i=>ids.filter(k=>literalAdj(i,k)).length===2)){let g=0;for(const i of ix)if(ids.filter(k=>literalAdj(i,k)).length===2)g|=1<<i;cycles.push({bad:65535^g,twin:g^m});}}
 const examples=[];for(const row of obj.examples){const a=row.numerators.map(BigInt),d=BigInt(row.denominator);
  ok(mass(a,65535)===d&&a.every((x,i)=>x>0n&&D*x>=d*L[i]),"point outside shifted simplex");
  ok(pick.every(t=>ix.reduce((s,i)=>s+G[i][t]*(D*a[i]-d*L[i]),0n)>=R*d),"projection plane failed");
  const energies=[];for(const q of maskData){const r=d/2n-mass(a,q.m);ok(r>=0n&&r<=a[q.j],"example mask feasibility");const f=a.map((x,i)=>q.m>>i&1?x:i===q.j?r:0n);energies.push(2n*edges.reduce((s,[i,j])=>s+f[i]*f[j],0n));}
  ok(energies.some(e=>25n*e<d*d),"example no sparse mask");
  ok(a.some((x,i)=>D*x<U[i][0]*d||D*x>U[i][1]*d),"point not outside original box");
  ok(ind.every(m=>5n*mass(a,m)<2n*d)&&2n*mass(a,255)<=d&&mass(a,38144)<=mass(a,27136)&&a.every(x=>80n*x<17n*d)&&nn.some(m=>40000n*mass(a,m)>13601n*d)&&25n*2n*edges.reduce((s,[i,j])=>s+a[i]*a[j],0n)>4n*d*d,"example not residual domain");
  ok(cycles.every(c=>31n*mass(a,c.bad)+30n*mass(a,c.twin)>2n*d&&300n*mass(a,c.bad)>d),"C5 covered example");
  ok(p4.every(rows=>rows.some(r=>r.v.reduce((s,z,i)=>s+BigInt(z)*a[i],0n)>BigInt(r.c)*d)),"P4 covered example");
  if(prior)ok(prior.cells.every(c=>c.rows.some(r=>r.a.reduce((s,z,i)=>s+BigInt(z)*a[i],0n)>BigInt(r.b)*d)),"earlier template covers example");
  examples.push({coordinate:row.feature,value_numerator:String(a[row.feature]),denominator:String(d)});
 }
 return{shifted_lower_bounds:L.filter(x=>x>0n).length,shift_residual:String(R),ordinary_mask_feasibility_inequalities:2*maskData.length,linear_certificate_planes:pick.length,explicit_upper_caps:0,mask_weights:maskData.map(q=>String(q.weight)),exact_matrix_equalities:136,all_original_box_points_included:true,min_original_box_plane_numerator:String(min),strict_external_examples:examples,scope:"For w>=0, sum w=1, 1000w>=L, each of the three masks feasible, and sum_i G_it*(1000w_i-L_i)>=341 at all eight active columns t, some mask has Q<1/25. This is a strict polyhedral enlargement of the previous entire box. It is not a global cover."};
}
const fs=require("node:fs");
if(!process.argv[2])throw Error("Usage: node verify_three_mask_projection.js projected_three_masks.json [mask_cells_114.json]");
const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),p=process.argv[3]?JSON.parse(fs.readFileSync(process.argv[3],"utf8")):null;
process.stdout.write(JSON.stringify(verifyProjection(data,p),null,2)+"\n");
