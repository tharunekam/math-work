'use strict';
const H=require('./high-sections.js'),S=require('./shapes.js'),M=require('./observers.js'),L=require('./low-sections.js');
function host(m,i){const s=S.classify(m)[i].seed,v=H.sections(s),pack=l=>l.map(([j,q])=>[j,q.map(String)]);return {mixed:m,index:i,H:v.H,leaves:v.leaves.map(pack),wide:v.wide.map(q=>({l:pack(q.l),w:q.w,upper:q.upper}))};}
function grade(data,start,end){const i=data.index,m=data.mixed,s=S.classify(m)[i].seed,st={shapes:0,feasible:[0,0,0],vertices:0,positive:0,curves:0,products:0,pairs:0,univariate:0},hits=[],bank=S.rootBank();
 for(let k=start;k<Math.min(end,data.leaves.length);k++){const z=M.restrict(s,data.leaves[k].map(([j,q])=>[j,q.map(BigInt)])),h=[];st.shapes++;L.runSeed(z,bank,st,h);if(h.length)hits.push({k,h});}return {m,i,a:start,b:Math.min(end,data.leaves.length),leaves:data.leaves.length,st,hits};}
module.exports={host,grade};if(require.main===module){const [op,type,i,a,b]=process.argv.slice(2);const t=type==='mixed',j=Number(i);console.log(JSON.stringify(op==='host'?host(t,j):grade(require('./sections-'+type+'-'+i+'.json'),Number(a),Number(b))));}
