'use strict';
const {integerPolynomials}=require('./verify_eight_seven_chords.js'),{fullTriangleSeedKernel}=require('./verify_two_triangle_full_seed.js'),{realAlgebraicBoxes}=require('./two_triangle_real_algebraic.js');
function sevenTriangleFiber(F,ctx,rootBox,box,ysign){
 const {c,add,sub,mul,div,neg,sqrt,overlap}=box,{at,sign,t}=rootBox,{P,G,G2,D,X,Y,delta}=ctx;
 const y=ysign===0?c(0):ysign<0?neg(sqrt(at(delta))):sqrt(at(delta)),value=z=>add(at(z[0]),mul(at(z[1]),y));
 const eZero=z=>{const a=sign(z[0]),b=ysign*sign(z[1]);if(!a&&!b)return true;if(!a||!b||a===b)return false;return sign(ctx.normE(z))===0;};
 const labels=[];for(const v of ctx.K){if(eZero(v))return null;if(!labels.some(g=>eZero(ctx.sub(v,g))))labels.push(v);}
 if(labels.length!==7||eZero(ctx.sub(ctx.N(X,Y),ctx.Q(G2))))return null;
 const pins=P.map(v=>v.map(a=>div(at(a),at(D)))),seed=[X,Y].map(a=>div(value(a),at(G))),K=labels.map(v=>div(value(v),at(G2))),orig=[...pins,seed],A=[[1,0],[-1,1],[0,-1]],poss=[];
 const nrm=v=>add(add(mul(v[0],v[0]),mul(v[0],v[1])),mul(v[1],v[1])),dist=(a,b)=>nrm(a.map((x,i)=>sub(x,b[i]))),scalar=k=>k?[BigInt(k)]:[];
 function numberOfLabels(intervals){const u=intervals.slice().sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);let n=0,r=null;for(const x of u){if(r===null||x[0]>r){n++;r=x[1];}else if(x[1]>r)r=x[1];}return n;}
 function eqPoint(a,b){return a.x.every((v,i)=>eZero(ctx.sub(ctx.scale(v,b.d),ctx.scale(b.x[i],a.d))));}
 function record(v,make){const distances=orig.map(p=>dist(p,v));if(numberOfLabels([...K,...distances])>8)return;
 let sym;const get=()=>sym||(sym=make());
 if(overlap(nrm(v),c(1))){const w=get();if(eZero(ctx.sub(ctx.N(...w.x),ctx.Q(F.mul(w.d,w.d)))))return;}
 if(v.every((x,i)=>overlap(x,seed[i]))&&eqPoint(get(),{x:[X,Y],d:G}))return;
 for(const a of poss)if(a.v.every((x,i)=>overlap(x,v[i]))&&eqPoint(a.get(),get()))return;
 poss.push({v,get,sp:distances});
 }
 const three=c(3),beta=pins[3];for(let i=0;i<7;i++)for(let j=0;j<7;j++)for(let k=0;k<7;k++){
 const a=div(sub(K[j],K[i]),three),b=div(sub(K[k],K[j]),three);for(const second of [false,true]){
 const v=second?[sub(mul(a,beta[0]),mul(b,beta[1])),add(add(mul(a,beta[1]),mul(b,beta[0])),mul(b,beta[1]))]:[a,b];
 record(v,()=>{const x=ctx.sub(labels[j],labels[i]),y=ctx.sub(labels[k],labels[j]),d=F.mul(scalar(3),G2);
 if(!second)return {x:[x,y],d};const [p,q]=P[3];
 return {x:[ctx.sub(ctx.scale(x,p),ctx.scale(y,q)),ctx.add(ctx.add(ctx.scale(x,q),ctx.scale(y,p)),ctx.scale(y,q))],d:F.mul(d,D)};});}}
 for(const p of P.slice(3)){const e=[F.add(D,p[0]),p[1]];
 for(let i=0;i<3;i++)for(let j=0;j<i;j++){const dx=A[j][0]-A[i][0],dy=A[j][1]-A[i][1],w=F.add(F.mul(e[0],scalar(2*dx+dy)),F.mul(e[1],scalar(dx+2*dy)));
 if(!sign(w))throw Error('nonhexagonal swapping line has repeated projection');const ev=e.map(at),wv=at(w);
 for(let l=0;l<7;l++)for(let m=0;m<7;m++){if(l===m)continue;
 const r=div(sub(K[l],K[m]),wv);record(ev.map(a=>mul(a,r)),()=>({x:e.map(a=>ctx.scale(ctx.sub(labels[l],labels[m]),a)),d:F.mul(G2,w)}));}}}
 record([c(0),c(0)],()=>({x:[ctx.Q([]),ctx.Q([])],d:[1n]}));
 const V=[...orig,...poss.map(z=>z.v)],E=V.map((v,i)=>V.slice(0,i).map(p=>dist(v,p))),intervals=E.flat().slice().sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0),ids=new Map();let r=null,id=-1;
 for(const v of intervals){if(r===null||v[0]>r){id++;r=v[1];}else if(v[1]>r)r=v[1];ids.set(v,id);}
 const M=E.map(row=>row.map(x=>ids.get(x))),base=[0,1,2,3,4,5,6],baseK=new Set(base.flatMap(i=>M[i])),hist={},rare={};let max=7,nodes=0;
 function search(S,start,col){nodes++;max=Math.max(max,S.length);if(S.length>=17){const counts=new Map();for(const i of S)for(const j of S)if(j<i){const h=M[i][j];counts.set(h,(counts.get(h)||0)+1);}const rr=[...counts.values()].filter(x=>x<=S.length).length;hist[S.length]=(hist[S.length]||0)+1;rare[rr]=(rare[rr]||0)+1;}
 for(let i=start;i<V.length;i++){const d=new Set([...col,...S.map(j=>M[i][j])]);if(d.size<=8)search([...S,i],i+1,d);}}
 search(base,7,baseK);return {sign:ysign,candidates:poss.length,max,nodes,hist,rare};
}
function gradeSevenTriangleOrbit(row,F,orbits,make,boxes){
 const ctx=make(F,row.tag,row.sign,true),fibers=[];for(const rr of row.remaining){const f=rr.f.split(',').map(BigInt),b=boxes(f,F);if(b.boxes.length!==rr.real)throw Error('Sturm mismatch');for(let i=0;i<b.boxes.length;i++){const field=b.field(b.boxes[i]),sd=field.sign(ctx.delta);if(sd<0)continue;for(const sign of ctx.split?[1]:sd===0?[0]:[-1,1]){const z=sevenTriangleFiber(F,ctx,field,b,sign);if(z)fibers.push({f:rr.f,root:i,...z});}}}
 return {index:row.i,tag:row.tag,fibers};
}

const rows=require('./two-triangles-seven-angles.json'),ids=process.argv.slice(2).map(Number);let fibers=0,maximum=0;for(const r of rows.filter(x=>!ids.length||ids.includes(x.i))){const z=gradeSevenTriangleOrbit(r,integerPolynomials(),null,fullTriangleSeedKernel,realAlgebraicBoxes);fibers+=z.fibers.length;for(const a of z.fibers){maximum=Math.max(maximum,a.max);if(a.max>=17&&Math.min(...Object.keys(a.rare).map(Number))<2)throw Error('uncertified rarity');}console.log(JSON.stringify(z));}console.log(JSON.stringify({fibers,maximum}));
