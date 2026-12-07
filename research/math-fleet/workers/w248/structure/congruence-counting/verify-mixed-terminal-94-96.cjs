'use strict';
const fs=require('node:fs'),path=require('node:path');
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function demand(test,reason){if(!test)throw Error(reason);}
const diam=n=>Math.floor(2*(n-4)/3)+2;
const I=[1,0,0,1],S=[0,1,-1,0],T=[1,1,0,1],V=[1,-1,0,1];
const can=x=>x.find(a=>a)<0?x.map(a=>-a):x;
const mul=([a,b,c,d],[e,f,g,h])=>can([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]);
const iv=([a,b,c,d])=>[d,-b,-c,a];
const mark=[I,S,T,V];
function shapes(q,n){return require('./verify-terminal-through-32.cjs').enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;}
function geometry(A,wc){
 const U=[...new Map(A.flatMap(x=>mark.map(m=>{const y=mul(x,m);return [y.join(),y];}))).values()];
 const d=(a,b)=>wc(mul(iv(a),b)).projectiveHeight;
 return {n:U.length,diam:Math.max(...U.flatMap(x=>U.map(y=>d(x,y)))),reach:Math.max(...A.flatMap(x=>U.map(y=>d(x,y)))),neighbors:A.map(x=>A.filter(y=>d(x,y)===1).length)};
}
const enabled=(choice,kind,k)=>choice===true||choice===kind||choice===kind+'-'+k;
function inventories(t,wc,replay){
 const sizes={...read('minimum-exchanged-pure-extents-90-92.json'),...read('minimum-additional-exchanged-extents-94-96.json')};
 for(const [key,z]of Object.entries(sizes)){
  demand(+key===z.q&&t[z.q][0]===2*z.n&&z.shapes>0&&z.shapes===z.diameters.length,'target size');
  if(enabled(replay,'extents',z.q)||z.q===6){
   const a=shapes(z.q,z.n).map(A=>geometry(A,wc));
   demand(a.every(g=>g.n===z.n)&&same(a.map(g=>g.diam),z.diameters),'target extents');
   if(z.q===6)demand(a.every(g=>g.reach<=4&&g.neighbors.every(n=>n===2)),'six-cycle target');
  }
 }
 const radii=read('reflected-grammar-radii-40-47.json');
 for(const K of [40,41,42,43,44,45,46,47]){
  const p=radii[K];demand(p.cutoff===25&&p.cap>0&&Object.keys(p.upper).length,'reflected chart coverage');
  if(enabled(replay,'grammar',K))demand(same(require('./reflected-grammar-radius.cjs').bound(K,p.cap,wc,p.cutoff),p.upper),'grammar radius '+K);
 }
 const iso=read('isolated-reflected-pure-census-94-96.json').small;
 const {reflected,evenReflected}=require('./reflected-odd-terminal.cjs');
 for(const [k,z]of Object.entries(iso)){
  for(const [n,row]of Object.entries(z.rows))demand(+n<=z.cap&&row[1]===(z.counts[n]||0),'fixed availability');
  if(enabled(replay,'fixed',k)){const got={};const census=(k%2?reflected:evenReflected)(+k,z.cap,{shapes:true,onShape:({size})=>got[size]=(got[size]||0)+1});demand(same(census.rows,z.rows)&&same(got,z.counts),'fixed shape replay '+k);}
 }
 const rotations=[[40,73,85],[46,85,85],[47,87,87]].map(([K,cap,union])=>{
  const r=read('isolated-reflected-rotation-union-'+[K,cap,union].join('-')+'.json');
  demand(r.K===K&&r.cap===cap&&r.unionCap===union&&r.minN===1341&&r.passing.length===0,'fixed relative rotation certificate');
  demand(Object.keys(r.census).length&&Object.entries(r.minimumTruncatedMisses).every(([n,k])=>k>union-n),'rotation deficit');
  if(enabled(replay,'rotations',K))demand(same(require('./reflected-isolated-rotation-union.cjs').count(K,cap,union),r),'fixed relative rotation replay');
  return r;
 });
 return {sizes,radii,iso,rotations};
}
function centerBound(q,cost,radii){
 let d=Math.min(2*(q-1),diam(cost)-2);const z=radii[q];
 if(z&&cost<=z.cap){const v=Object.entries(z.upper).filter(([n])=>n<=cost).map(([,u])=>u);
  if(!v.length)return -1;d=Math.min(d,2*Math.max(...v));}
 return d;
}
function unavailable(q,n,iso){return iso[q]&&n<=iso[q].cap&&!Object.entries(iso[q].counts).some(([k,v])=>+k<=n&&v>0);}
function allFixed(m,h,t,fixed,{radii,iso,rotations}){
 const p=(m-2*h)/2,stats={deficient:0,paidByRotations:0,noShape:0,isolatedUnion:0};
 for(let j=0;2*j<=p;j++){
  function visit(left,maxQ,base,parts){
   if(base>=2*m)return;
   if(left){for(let q=Math.min(left,maxQ);q>=1;q--)visit(left-q,q,base+2*fixed(q),[...parts,q]);return;}
   stats.deficient++;
   let credit=0;
   for(let u=0;u<=j;u++){
    const extra=Math.floor((2*m-1-base-credit)/2),C=t[j][h]+extra,R=Math.floor((C-(h===1?6:4))/3);
    if(parts.some(q=>unavailable(q,fixed(q)+extra,iso)||centerBound(q,fixed(q)+extra,radii)<0)){stats.noShape++;return;}
    demand(2*u+R+1<38&&parts.every(q=>centerBound(q,fixed(q)+extra,radii)<54-4*u),'fixed reflected hit '+[m,h,j,parts,u]);
    credit+=u===0?4*h:4;if(base+credit>=2*m){stats.paidByRotations++;return;}
   }
   demand(j===0,'ran out of marked paired sources');
   const extra=Math.floor((2*m-1-base-credit)/2);
   if(parts.some(q=>unavailable(q,fixed(q)+extra,iso))){stats.noShape++;return;}
   const q=parts[0],rightCap=fixed(q)+extra,unionCap=Math.floor((2*m-1-credit-2*t[0][h])/2);
   demand(centerBound(q,rightCap,radii)<54,'isolated pure rotations could meet both cusp stars');
   demand(rotations.some(z=>z.K===q&&z.cap>=rightCap&&z.unionCap>=unionCap),'fixed isolated union '+[m,h,parts,rightCap,unionCap]);
   stats.isolatedUnion++;
  }visit(p-2*j,p,2*t[j][h],[]);
 }
 return stats;
}
function verify(m,wc,inv,replay=false){
 demand([94,96].includes(m),'population');
 const profile=read('signed-split-star-profile.json'),t=profile.complete.profile,fixed=q=>q%2?2*Math.ceil(t[q][0]/4):t[q][0]/2;
 const parts=profile.levels.find(v=>v.m===m).parts;
 demand(same(parts,require('./verify-signed-split-star-profile.cjs').mixedParts(m,t,Object.fromEntries(t.map((_,q)=>[q,fixed(q)])))),'all integer partitions');
 const fixedStats=[1,2].map(h=>allFixed(m,h,t,fixed,inv)),local=read('intrinsic-two-sided-cusp-minima.json'),stats={};
 function record(tag){stats[tag]=(stats[tag]||0)+1;}
 const rows=read('mixed-'+m+'-triage.json');let index=0;
 for(const group of parts)for(const r of group.unpaid){
  if(r.allFixed)continue;const s=group.s,h=s/2,{j,parts:qs,gap}=r,q=qs.find(k=>qs.filter(w=>w===k).length>=2);
  const paired=[...new Set(qs)].reduce((a,k)=>a+Math.floor(qs.filter(v=>v===k).length/2),0);
  demand(paired===1||same(qs,[6,6,6,6]),'unhandled reflection pairing');
  const z=rows[index++];demand(same([z.m,z.s,z.j,z.parts,z.q,z.gap],[m,s,j,qs,q,gap]),'exchange row');
  const rest=qs.slice();rest.splice(rest.indexOf(q),1);rest.splice(rest.indexOf(q),1);
  const n0=t[q][0]/2;let option=0;
  for(let e=0;4*e<gap;e++){
   const budget=gap-4*e,f=Math.floor((budget-1)/4),n=n0+e,C=t[j][h]+Math.floor((budget-1)/2),R=Math.floor((C-(h===1?6:4))/3),a=f?2:0,J=f?4:2;
   const U=e?Math.min(2*q,diam(n)):Math.max(...inv.sizes[q].diameters);
   const W=Math.max(0,...rest.map(k=>Math.min(2*k,diam(fixed(k)+Math.floor((budget-1)/2)))));
   const o=z.opt[option++];demand(same([o.e,o.C,o.R,o.U,o.W,o.n,o.f],[e,C,R,U,W,n,f])&&f<=1,'budget allocation');
   const anchor=(!f||h+j>=2)&&a+R+1<38&&(!W||2*a+W<56);
   const root=2*R+1<38&&2*R+Math.max(U,W)<56;
   const propagation=anchor&&a+U+J+R+1<38&&2*a+2*U+J<56&&(!W||2*(a+U+J)+W<56);
   const overflow=j+h-f>n||j-f>n-Math.ceil(q/3);
   const min=j<=12?Math.min(...local[j].filter(x=>x.h===h).map(x=>x.minimum)):0;
   let tag=o.tag;
   if(tag==='intrinsic'){demand(anchor&&a+R+1+U<38&&(!W||2*(R+1)+W<56)&&2*R+2<56&&min>C,'two-sided local marks');}
   else if(tag==='capacity'){demand(root&&overflow,'direct target capacity');}
   else if(tag==='propagated'){demand(propagation&&overflow,'propagated target capacity');}
   else if(tag==='reverse'){demand(!f&&anchor&&2*U<38&&q>4*(j+h)&&U+R+1<56&&(!W||2*U+W<56),'reverse rotations');}
   else if(tag==='four-six'){demand(s===2&&j===11&&q===6&&same(qs,[6,6,6,6])&&!f&&gap===2&&n===12&&U===5&&R===13&&min>C&&2*R+1+U<38&&2*(R+1)+U<56&&2*(R+1)+4+U<38&&2*(R+1+U)<56&&R+1+4+R+U<56&&j+h+6>n,'second hexagon');}
   else if(tag==='isolated'){
    demand(!j&&h===1&&gap<=4&&!e&&W<56,'isolated anchor');
    if(rest.some(k=>unavailable(k,fixed(k)+Math.floor((gap-1)/2),inv.iso)))tag='isolated-unavailable';
    else if(q===6)demand(U===5&&56-2*U>W&&q>4,'isolated six-cycle');
    else demand(q===23&&rest.length===0&&U+8<38&&8+1<56,'local five reverse centers');
   }else if(tag==='literal'&&j===1){
    demand(q===6&&!f&&!e&&U===5&&n===12&&anchor&&56-2*U>W&&U+R+1<56,'two close stars cannot cover hexagon');tag='two-stars';
   }else{
    demand(tag==='literal'&&j>=13&&!f&&!e&&root,'literal anchoring');
    const y=read('mixed-'+m+'-physical-transfer-'+(index-1)+'-'+e+'.json');
    demand(same([y.m,y.s,y.j,y.q,y.n,y.cap,y.parts,y.gap,y.R,y.fixedDiameter],[m,s,j,q,n,C,qs,gap,R,W]),'literal chart metadata');
    demand(y.unpaid.length===0&&y.records.length===inv.sizes[q].shapes&&y.records.every((v,i)=>v.index===i&&v.exposed===0&&v.cases.length===0&&v.diameter===inv.sizes[q].diameters[i]),'all marked placements');
    if(enabled(replay,'transfers',m)){const test=s===2?require('./physical-single-cusp-transfer.cjs').singleTransfer:require('./physical-adjacent-cusp-transfer.cjs').adjacentTransfer;
     for(const A of shapes(q,n))demand(test(A,j,C).exposed===0,'literal physical transfer replay');}
   }
   record(tag);
  }
  demand(option===z.opt.length,'all growth options');
 }
 demand(index===rows.length,'complete exchange traversal');
 return {m,partitions:parts.map(v=>[v.s,v.nParts,v.def,v.lower,v.unpaid.length]),fixedStats,exchangeRows:index,options:stats};
}
module.exports={inventories,verify};
