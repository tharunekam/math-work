'use strict';
const fs=require('node:fs'),path=require('node:path');
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),'utf8')),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const capDiam=n=>Math.floor(2*(n-4)/3)+2;

function checkExtents(sizes,t,wc,replay){
 const marks=[[1,0,0,1],[0,1,-1,0],[1,1,0,1],[1,-1,0,1]];
 const can=A=>A.find(x=>x)<0?A.map(x=>-x):A;
 const mul=([a,b,c,d],[e,f,g,h])=>can([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]);
 const inv=([a,b,c,d])=>[d,-b,-c,a];
 const cache=new Map();
 function height(A){const key=A.join();if(!cache.has(key))cache.set(key,wc(A).projectiveHeight);return cache.get(key);}
 for(const [key,x] of Object.entries(sizes)){
  const {q,n,shapes,diameters}=x;
  if(q!==+key||t[q][0]!==2*n||shapes!==diameters.length||!shapes)throw Error('pure extent metadata');
  if(!replay)continue;
  const A=require('./verify-terminal-through-32.cjs').enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;
  const ds=A.map(a=>{const U=[...new Map(a.flatMap(x=>marks.map(m=>{const v=mul(x,m);return [v.join(),v];}))).values()];if(U.length!==n)throw Error('pure right size');
   let diameter=0;for(const x of U)for(const y of U)diameter=Math.max(diameter,height(mul(inv(x),y)));return diameter;});
  if(!eq(ds,diameters))throw Error('true minimum pure shape extents at '+q);
 }
}

function fixedCredit(m,h,t,fixed){
 const p=(m-2*h)/2,isolated=[];let deficient=0,maxRadius=0;
 for(let j=0;2*j<=p;j++){
  function visit(left,largest,cost,parts){
   if(cost>=2*m)return;
   if(left){for(let q=Math.min(left,largest);q>=1;q--)visit(left-q,q,cost+2*fixed(q),[...parts,q]);return;}
   deficient++;const extra=Math.floor((2*m-cost-1)/2),C=t[j][h]+extra,R=Math.floor((C-(h===1?6:4))/3);
   maxRadius=Math.max(maxRadius,R);
   if(j&&162+2*t[j][h]<2*m)throw Error('large fixed component plus nonisolated cusps');
   if(!j)for(const q of new Set(parts)){const n=fixed(q)+extra;if(n>=81)isolated.push([parts,q,n]);}
  }visit(p-2*j,p,2*t[j][h],[]);
 }
 const expected=m===90?(h===1?[[[44],44,83]]:[]):(h===1?[[[45],45,85],[[44,1],44,81]]:[[[44],44,81]]);
 if(!eq(isolated,expected)||maxRadius+1>=38)throw Error('initial fixed split rotation');
 return {deficient,maxRadius,isolated};
}
function verify(m,wc,replay=false){
 if(![90,92].includes(m))throw Error('population');const pro=read('signed-split-star-profile.json'),t=pro.complete.profile,level=pro.levels.find(v=>v.m===m),sizes=read('minimum-exchanged-pure-extents-90-92.json');
 checkExtents(sizes,t,wc,replay);
 const fixed=q=>q%2?2*Math.ceil(t[q][0]/4):t[q][0]/2;
 if(!eq(level.parts,require('./verify-signed-split-star-profile.cjs').mixedParts(m,t,Object.fromEntries(t.map((_,q)=>[q,fixed(q)])))))throw Error('partition enumeration');
 const expected=m===90?[[2,246211,262,221,69],[4,205290,130,92,2]]:[[2,294424,304,253,50],[4,246211,171,132,22]];
 if(!eq(level.parts.map(v=>[v.s,v.nParts,v.def,v.lower,v.unpaid.length]),expected))throw Error('profile totals');
 const initialFixed=[1,2].map(h=>fixedCredit(m,h,t,fixed));
 const actual=read('intrinsic-two-sided-cusp-minima.json'),local=(j,h)=>Math.min(...actual[j].filter(r=>r.h===h).map(r=>r.minimum));
 const geometry=require('./verify-reflected-high-cusp-extents.cjs');for(const [K,cap,limit]of [[42,76,47],[43,78,47],[44,83,51],[45,85,51]]){const y=read('reflected-high-cusp-diameter-'+K+'.json');if(y.cap!==cap||y.limit!==limit||y.passing||!Object.keys(y.counts).length)throw Error('fixed center diameter');
  if(replay&&!eq(y,geometry.diameterCheck(K,cap,limit,wc)))throw Error('fixed shape diameter replay');}
 for(const [K,cap]of [[44,81],[45,83]]){const y=read('reflected-isolated-cusp-shapes-'+K+'-cap-'+cap+'.json');if(y.passing.length||!eq(y.census,K===44?{80:560,81:200}:{82:100}))throw Error('fixed isolated shape count');
  if(replay){const x=geometry.isolatedCheck(K,cap);if(!eq(x,{K,cap,census:y.census,relativeRotations:y.relativeRotations,allMaps:y.allMaps,passing:0}))throw Error('fixed relative rotation replay');}}
 const k38=read('reflected-isolated-cusp-shapes-38-cap-69.json');if(k38.cap!==69||Object.keys(k38.census).length)throw Error('fixed 38 exposure');
 let i=0;const stats={m,initialFixed,fixedAssignments:0,isolatedExchanges:0,reverseTarget:0,ordinaryIntrinsic:0,literalTransfers:0,fixedCapacity:0,propagatedCapacity:0,sixGapIntrinsic:0,sixGapCapacity:0,fourHexagons:0};
 for(const g of level.parts)for(const r of g.unpaid){const {j,parts,gap}=r,s=g.s,h=s/2,C=t[j][h]+Math.floor((gap-1)/2),R=Math.floor((C-(s===2?6:4))/3);
  // Any involution fixing all parts is treated, including repeated sizes.
  if(j){if(R+5>=38||162+2*t[j][h]<2*m||gap>2*s+8)throw Error('fixed split or radius');
   if(gap>2*s&&150+2*t[j][h]+2*s<2*m&&!(j===1&&parts.length===1&&parts[0]===m/2-3))throw Error('first fixed marked source');
   if(gap>2*s+4&&(j<2||138+2*t[j][h]+2*s+4<2*m))throw Error('second fixed marked source');
  }else if(!r.allFixed&&gap>2*s)throw Error('isolated repeated fixed assignment');
  if(r.allFixed){stats.fixedAssignments++;if(!j&&!((s===2&&parts.length===1&&parts[0]===m/2-1)||(m===90&&eq(parts,[38,6]))))throw Error('fixed isolated case');continue;}
  if(!j){if(s!==2||gap!==4||!(m===90&&eq(parts,[22,22])||eq(parts,[m===90?32:33,6,6])))throw Error('isolated exchanges');stats.isolatedExchanges++;continue;}
  const q=parts.find(k=>parts.filter(x=>x===k).length>=2),n=t[q][0]/2,idx=i++,rest=parts.slice();rest.splice(rest.indexOf(q),1);rest.splice(rest.indexOf(q),1);
  const U=sizes[q]?Math.max(...sizes[q].diameters):Math.min(2*q,capDiam(n)),W=Math.max(0,...rest.map(k=>Math.min(2*k,capDiam(fixed(k)+Math.floor((gap-1)/2)))));
  if(gap===6&&j===16){if(!eq(parts,[6,6])||j+h-1<=13||2+8+4+R+1>=38||4+2*8+4>=53)throw Error('single exception propagation');stats.sixGapCapacity++;continue;}
  if(gap===6&&j===6){if(!eq(parts,[16,16])||n!==30||U!==13)throw Error('six-center target census');for(const extra of [0,1]){const c=C-2*extra,rad=Math.floor((c-(s===2?6:4))/3),diam=extra?capDiam(n+1):U;
    if(local(j,h)<=c||2*rad+1+diam>=38||2*rad+2>=53||j+h<2)throw Error('six-gap two-sided footprint');}stats.sixGapIntrinsic++;continue;}
  if(gap>4)throw Error('uncovered deficit');
  if(parts.length===4){if(!eq(parts,[6,6,6,6])||s!==2||j!==10||gap!==2||U!==5||n!==12||local(j,h)<=C||2*R+1+U>=38||2*(R+1+U)>=38||2*(R+1)+U>=53||R+1+U+R+U>=53||j+h+q<=n)throw Error('four hexagons');stats.fourHexagons++;continue;}
  const rooted=2*R+1<38&&2*R+Math.max(U,W)<53;
  if(j+h>n){if(rooted)stats.fixedCapacity++;else{if(U+3+R>=38||2*U+2>=53||W&&2*(U+2)+W>=53||R+1>=38||W>=53)throw Error('target spanning propagation');stats.propagatedCapacity++;}continue;}
  if(!rooted)throw Error('source rotations not anchored');
  if(j===1&&q===21){if(m!==90||!eq(parts,[21,21])||U!==17||2*U>=38||U+R+1>=53||q<=4*(j+h))throw Error('reverse pure target');stats.reverseTarget++;continue;}
  if(j<=12&&local(j,h)>C&&2*R+1+U<38&&(!W||2*(R+1)+W<53)&&2*R+2<53){stats.ordinaryIntrinsic++;continue;}
  const a=read('mixed-'+m+'-remaining-placement-'+idx+'.json');if(!eq([a.m,a.s,a.j,a.q,a.n,a.cap,a.parts,a.gap],[m,s,j,q,n,C,parts,gap])||a.unpaid.length||!a.records.length)throw Error('uncovered physical placement '+[m,idx]);
  if(replay&&!eq(a,require('./verify-cusp-translation-rescues.cjs').rescue({m,s,j,q,n,cap:C,parts,gap},wc)))throw Error('placement replay');
  for(const w of a.records){if(w.cases.length!==w.exposed)throw Error('exposure');for(const x of w.cases){if(x.next<=C||x.witnesses.reduce((v,t)=>v+t.gain,x.score)!==x.next||x.witnesses.some(t=>t.d+w.diameter>=38||W&&2*t.d+W>=53||t.d+R+1>=53))throw Error('unprotected literal shear');}}
  stats.literalTransfers++;
 }
 if(i!==(m===90?37:32))throw Error('uncovered exchange');return stats;
}
module.exports={verify};
