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

function verifyResidualBox(data,prior) {
 const ok=(x,s)=>{if(!x)throw Error(s);},ix=Array.from({length:16},(_,i)=>i),B=data.bounds.map(r=>r.map(BigInt)),D=BigInt(data.box_denominator),O=ix.reduce((s,i)=>s+B[i][0],0n),R=D-O,edges=[];
 ok(D===1000n&&B.length===16&&R>0n,"invalid box");
 for(const i of ix)for(let j=i+1;j<16;j++)if(literalAdj(i,j))edges.push([i,j]);
 const mass=(w,m)=>ix.reduce((s,i)=>s+((m>>i)&1?w[i]:0n),0n);
 function minLinear(c){const w=B.map(v=>v[0]);let rem=R;const order=ix.slice().sort((i,j)=>c[i]<c[j]?-1:c[i]>c[j]?1:i-j);for(const i of order){const add=B[i][1]-w[i]<rem?B[i][1]-w[i]:rem;rem-=add;w[i]+=add;}ok(rem===0n,"empty box");return ix.reduce((s,i)=>s+c[i]*w[i],0n);}
 const nn=ix.map(i=>ix.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0));
 let lowDegree=0n,minStrong=100000n,minBad=10000n,cycles=0;
 for(const m of nn){const d=minLinear(ix.map(i=>BigInt((m>>i)&1)));if(d>lowDegree)lowDegree=d;}
 for(let m=0;m<65536;m++){const ids=ix.filter(i=>m>>i&1);if(ids.length!==5||!ids.every(i=>ids.filter(j=>literalAdj(i,j)).length===2))continue;cycles++;let twins=0;for(const i of ix)if(ids.filter(j=>literalAdj(i,j)).length===2)twins|=1<<i;
 const bad=65535^twins,tau=twins^m,s=minLinear(ix.map(i=>31n*BigInt((bad>>i)&1)+30n*BigInt((tau>>i)&1))),e=minLinear(ix.map(i=>BigInt((bad>>i)&1)));if(s<minStrong)minStrong=s;if(e<minBad)minBad=e;}
 ok(cycles===158&&minStrong>2n*D&&300n*minBad>D&&40000n*lowDegree>13601n*D,"not outside earlier regions");
 const lo=B.map(r=>r[0]),hi=B.map(r=>r[1]),V=ix.map(k=>lo.map((x,i)=>x+(i===k?R:0n))),pairs=[];
 for(const i of ix)for(let j=i;j<16;j++)pairs.push([i,j]);
 const out=Array(pairs.length).fill(0n),feas=[];
 for(const[tag,mul0]of data.energy_Farkas){const [type,a0,b0]=tag.split(":"),mul=BigInt(mul0);ok(mul>0n,"negative multiplier");let row;
 if(type==="bad"){const m=Number(a0),j=Number(b0),T=m|(1<<j);ok(j>=0&&j<16&&m>=0&&m<65536&&!(m>>j&1),"invalid mask");
 const maxI=-minLinear(ix.map(i=>-BigInt((m>>i)&1))),minT=minLinear(ix.map(i=>BigInt((T>>i)&1)));ok(2n*maxI<=D&&2n*minT>=D,"mask not universally feasible");
 feas.push({mask:m,pivot:j,max_base_mass_numerator:String(maxI),min_base_plus_pivot_numerator:String(minT)});
 const F=V.map(w=>{const r=D/2n-mass(w,m);return w.map((v,i)=>m>>i&1?v:i===j?r:0n);});
 row=pairs.map(([a,b])=>D*D/25n-edges.reduce((s,[i,j])=>s+F[a][i]*F[b][j]+F[a][j]*F[b][i],0n));
 }else if(type==="marg"){const k=Number(a0),U=hi[k]-lo[k];row=pairs.map(([a,b])=>R*(BigInt(a===k)+BigInt(b===k))-2n*U);
 }else if(type==="rlt"){const k=Number(a0),t=Number(b0),U=hi[k]-lo[k];row=pairs.map(([a,b])=>R*(BigInt(a===k&&b===t)+BigInt(b===k&&a===t))-U*(BigInt(a===t)+BigInt(b===t)));
 }else throw Error("unrecognized row");for(let i=0;i<out.length;i++)out[i]+=mul*row[i];
 }
 ok(out.every(x=>x>0n),"weighted sum is not a strict contradiction");
 const P=[[0,0],[91,0],[91,13],[85,35],[79,47],[65,65],[47,79],[35,85],[13,91],[0,91]],base=[];
 for(const i of ix)base.push({v:ix.map(k=>i===k?-1000:0),c:-Number(lo[i])},{v:ix.map(k=>i===k?1000:0),c:Number(hi[i])});
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),patterns=enumerateP4EdgeFamily(),map=new Map(data.P4_infeasibility_Farkas.map(([s,j,z])=>[s+":"+j,z]));
 ok(map.size===1152&&patterns.length===1152,"incomplete structural exclusions");
 for(const p of patterns){const mult=map.get(p.support+":"+p.pivot),rows=[...base,...p4Rows({I:p.mask,j:p.pivot,a:p.p4,b:p.edge},P)].map(r=>{const d=r.v.reduce((a,b)=>gcd(a,b),Math.abs(r.c))||1;return{v:r.v.map(x=>BigInt(x/d)),c:BigInt(r.c/d)};});
  ok(mult&&mult.every(([j,m])=>Number.isInteger(j)&&j>=0&&j<rows.length&&Number.isInteger(m)&&m>=0),"structural separator data");
  ok(ix.every(i=>mult.reduce((s,[j,m])=>s+BigInt(m)*(rows[j].v[i]-rows[j].c),0n)>0n),"structural separator sign");}
 const x=data.anchor.numerators.map(BigInt),d=BigInt(data.anchor.denominator);ok(x.every((v,i)=>v>0n&&D*v>=d*lo[i]&&D*v<=d*hi[i])&&mass(x,65535)===d,"bad anchor");
 ok(2n*mass(x,255)<=d&&mass(x,38144)<=mass(x,27136)&&25n*2n*edges.reduce((s,[i,j])=>s+x[i]*x[j],0n)>4n*d*d,"anchor balance/total energy");
 for(let m=0;m<65536;m++)if(edges.every(([i,j])=>(m&((1<<i)|(1<<j)))!==((1<<i)|(1<<j))))ok(5n*mass(x,m)<2n*d,"anchor independent ceiling");
 if(prior)ok(prior.cells.every(c=>c.rows.some(r=>r.a.reduce((s,z,i)=>s+BigInt(z)*x[i],0n)>BigInt(r.b)*d)),"anchor already in supplied mask bank");
 return{box_denominator:String(D),shifted_simplex_mass_numerator:String(R),structural_P4_exclusions:map.size,induced_C5s:cycles,
 minimum_31e_plus_30tau_numerator:String(minStrong),minimum_e_numerator:String(minBad),lower_bound_on_max_degree_numerator:String(lowDegree),
 three_universally_feasible_masks:feas,nonnegative_Farkas_terms:data.energy_Farkas.length,lift_columns:out.length,
 minimum_positive_column:String(out.reduce((a,b)=>a<b?a:b)),maximum_column:String(out.reduce((a,b)=>a>b?a:b)),
 anchor_outside_prior_cells:prior?prior.cells.length:null,
 result:"On the entire normalized box, at least one of the three displayed masks has ordered energy strictly below 1/25. The proof uses no hobs hypothesis, PSD cut, or numerical infeasibility verdict.",global_cover:false,lean_checked:false};
}
const fs=require("node:fs");
if(!process.argv[2])throw Error("Usage: node verify_three_mask_lift.js three_mask_lift.json [mask_cells_114.json]");
const d=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),p=process.argv[3]?JSON.parse(fs.readFileSync(process.argv[3],"utf8")):null;
process.stdout.write(JSON.stringify(verifyResidualBox(d,p),null,2)+"\n");
