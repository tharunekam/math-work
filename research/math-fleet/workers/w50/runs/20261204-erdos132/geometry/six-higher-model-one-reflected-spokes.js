'use strict';
const {bank,cyclo,pg,specialize,dec,gg}=require('./six-higher-eight-pin-curve-sieve.js');
const {zmat,prodZ,diffZ,primitiveMat}=require('./six-higher-model-nine-projection.js');
function modelOneBank(chart){
 const B=bank(chart),{L,merge,mult,addM,comps}=B,Z=new Map(),constant=v=>{const q=new Map();addM(q,0,0,0,v);return q;},sub=(a,b)=>merge(a,b,-1),add=(a,b)=>merge(a,b),sc=(a,n)=>merge(Z,a,n);
 const H=L[0],K=sub(constant(3),H),V=sub(constant(4),H),HV=mult(H,V),H2V=mult(H,HV),diff=[],four=constant(4);
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)if(j!==i)diff.push({i,j,D:sub(L[i],L[j]),S:add(L[i],L[j])});
 const polynomial=M=>{if(!M.size)return new Map();const ts=[...M].map(([k,v])=>[...dec(k).slice(0,2),v]),x=Math.min(...ts.map(t=>t[0])),y=Math.min(...ts.map(t=>t[1]));return new Map(ts.map(([a,b,c])=>[(a-x)*256+b-y,c]));};
 const div=(P,D)=>{if(!P.size||!D.size)throw Error('invalid polynomial quotient');const Q=new Map(),a=new Map(P),m=Math.max(...D.keys()),c=D.get(m);
 while(a.size){const l=Math.max(...a.keys()),k=l-m;if(k<0||l%256<m%256||a.get(l)%c)return null;const q=a.get(l)/c;Q.set(k,q);
 for(const [i,v] of D){const t=(a.get(i+k)||0)-v*q;if(t)a.set(i+k,t);else a.delete(i+k);}}
 return Q;};
 const seen=new Set(),discs=[];for(const {x,y,order} of comps){const key=[x,y,order].join();if(seen.has(key))continue;seen.add(key);
 const M=new Map();for(const [i,t] of cyclo(order).entries())if(t)addM(M,x*i,y*i,0,t);discs.push(polynomial(M));}
 const sat=P=>{P=polynomial(P);if(!P.size)return P;for(const D of discs)for(;;){const Q=div(P,D);if(Q===null)break;P=Q;}return P;};
 const toTerms=P=>[...P].map(([k,v])=>[Math.floor(k/256),k%256,0,v]);
 const gen=(a,b)=>{const F=sub(b.D,mult(K,a.D)),A=sub(a.S,b.S),E=add(add(add(mult(A,A),mult(HV,mult(a.D,a.D))),sc(mult(HV,A),2)),mult(H2V,sub(four,sc(a.S,2))));
 return {first:toTerms(sat(F)),second:toTerms(sat(E)),generic:!F.size};};
 return {diff,gen};}
function modelOnePilot(chart){const b=modelOneBank(chart),tot={},pending=[],proofs=[];for(const a of b.diff)for(const v of b.diff){
 if(a.i>a.j)continue;const {first,second,generic}=b.gen(a,v),tag=[a.i,a.j,v.i,v.j];
 if(generic){tot.generic=(tot.generic||0)+1;continue;}if(first.length===1||second.length===1){tot.forbidden=(tot.forbidden||0)+1;continue;}
 let cut=null;for(const at of [37,41,59,67,71,79]){try{const A=specialize(first,at,true,1),B=specialize(second,at,true,1);if(pg(A,B).length===1){cut=at;break;}}catch(e){if(e.message!=='bad specialization degree')throw e;}}
 if(cut!==null)tot.finite=(tot.finite||0)+1;else pending.push(tag);}
 return {tot,pending};}
function modelOneSix(chart){const B=modelOneBank(chart),{L,merge,mult,addM}=bank(chart),sub=(a,b)=>merge(a,b,-1),add=(a,b)=>merge(a,b);
 const char=(x,y)=>{const v=new Map();addM(v,-x,-y,0,1);return v;},s0=sub(char(1,0),char(0,0)),s1=sub(char(1,1),char(0,-1)),c0=sub(add(char(2,0),char(-1,0)),add(char(1,0),char(0,0))),c1=sub(add(char(1,1),char(0,-1)),add(char(1,0),char(0,0)));
 const toTerms=M=>[...M].map(([k,v])=>[...dec(k),v]);return {...B,extra:(a,b,c)=>[toTerms(sub(mult(s0,c.D),mult(s1,a.D))),toTerms(sub(mult(c0,sub(a.S,c.S)),mult(c1,sub(a.S,b.S))))]};}
function modelOneSixPilot(chart,words){const B=modelOneSix(chart),out=[];for(const [i,j,k,l] of words){const a=B.diff.find(t=>t.i===i&&t.j===j),b=B.diff.find(t=>t.i===k&&t.j===l),z=B.gen(a,b),pending=[];for(const c of B.diff){const E=B.extra(a,b,c),probes=[z.first,z.second,...E].filter(t=>t.length);let ok=false;
 for(const s of [37,41,59,67]){try{const p=probes.reduce((a,q)=>pg(a,specialize(q,s,true,1)),[]);if(p.length===1){ok=true;break;}}catch(e){if(e.message!=='bad specialization degree')throw e;}}
 if(!ok)pending.push([c.i,c.j]);}out.push([i,j,k,l,pending]);}return out;}
function gcdV(P,Q){const norm=P=>{while(P.length&&!P.at(-1).length)P.pop();if(!P.length)return [];return primitiveMat(P).rows;},sub=(a,b)=>diffZ(a,b);
 P=norm(P.slice());Q=norm(Q.slice());while(Q.length){while(P.length>=Q.length){const i=P.length-Q.length,A=P.at(-1),B=Q.at(-1),R=P.map(t=>prodZ(t,B));for(let j=0;j<Q.length;j++)R[i+j]=sub(R[i+j],prodZ(Q[j],A));P=norm(R);} [P,Q]=[Q,P];}return P;}
function modelOneUnit(chart,a,b){const {L,merge,mult,addM}=bank(chart),four=new Map();addM(four,0,0,0,4);return [...merge(mult(L[0],merge(a.S,four,-1)),merge(a.S,b.S,-1),-1)].map(([k,v])=>[...dec(k),v]);}
function modelOneResidual(chart,words){const B=modelOneSix(chart),counts=[];const mprod=(p,q)=>{let r=Array.from({length:p.length+q.length-1},()=>[]);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]=diffZ(r[i+j],prodZ(p[i],q[j]).map(x=>-x));return r;};
 for(const [i,j,k,l,cs] of words){const a=B.diff.find(t=>t.i===i&&t.j===j),b=B.diff.find(t=>t.i===k&&t.j===l),J=zmat(modelOneUnit(chart,a,b));const q=B.gen(a,b),Y=[q.first,q.second].filter(t=>t.length).map(F=>zmat(F));
 for(const [x,y] of cs){const c=B.diff.find(t=>t.i===x&&t.j===y),E=[...Y,...B.extra(a,b,c).filter(t=>t.length).map(F=>zmat(F))];const g=E.reduce(gcdV,[]);if(!g.length){counts.push([i,j,k,l,x,y,'all']);continue;}let v=[[1n]];for(let h=1;h<g.length;h++)v=mprod(v,J);const d=gcdV(g,v).length;
 counts.push([i,j,k,l,x,y,g.length-1,d-1,g.length===d?'closed':'open']);}}
 return counts;}

module.exports={modelOneBank,modelOneSix,modelOneUnit,modelOnePilot,modelOneSixPilot,modelOneResidual,gcdV};
if(require.main===module){const Z=require('./six-higher-torus-charts.js').torus(require('./six-circular-angular-sections.json').higherSections[1]);const a=modelOnePilot(Z),b=modelOneSixPilot(Z,[[4,5,3,6],...a.pending]);console.log(JSON.stringify({four:a,six:b,final:modelOneResidual(Z,b)}));}
