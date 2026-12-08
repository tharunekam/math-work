'use strict';
const {circleField,rootAtoms,extendRootAtoms}=require('../verify_eight_seven_chords.js');
const {fastRing}=require('../six-joint-certified-polynomial-precheck.js');
function genericPaletteFibers(info,lineCap=3){
 const {h,sites}=info.chart,k=1+Math.max(...sites.map(q=>q[0])),d=2*(k-1),R=fastRing(circleField(2*h),2*h),{root,one,shift,times,minus,pack,without}=R;
 const mono=(i,j)=>shift([root(j)],i),S=shift([one],d),parse=s=>s?s.split(';').map(v=>v.split(',').map(BigInt)):[];
 const pts=sites.map(([i,j])=>[mono(d+2*i,2*j),mono(d-2*i,-2*j),S]);
 const skip=info.axes.length>0;if(!skip)pts.push([[],[],[one]]);
 const generic=info.generic.map(t=>[parse(t.x),parse(t.y),parse(t.d)]);pts.push(...generic);
 let banned=shift([one],1);for(let i=1;i<=2*(k-1);i++)banned=times(banned,minus(shift([one],2*h*i),[one]));
 for(const p of pts)if(without(p[2],banned).length>1)throw Error('nonangular coordinate pole');
 const labs=[],ids=[];function diff(p,q){return minus(times(p[0],q[1]),times(q[0],p[1]));}
 for(let i=0;i<pts.length;i++){ids[i]=[];for(let j=0;j<i;j++){const x=pts[i],y=pts[j],H=times(x[2],y[2]),v=[times(diff([x[0],x[2]],[y[0],y[2]]),diff([x[1],x[2]],[y[1],y[2]])),times(H,H)];let l=labs.findIndex(t=>!diff(t,v).length);if(l<0){l=labs.length;labs.push(v);}ids[i][j]=l;}}
 const pinned=[0,1,2,3,4],A=new Set(ids.slice(0,5).flat()),target=17-lineCap*info.axes.length,seen=new Set(),poly=new Set();let genericAdmitted=0,subsets=0;
 function grade(picked,start){if(picked.length===target){
   subsets++;const c=new Set(A);for(let i=5;i<picked.length;i++)for(let j=0;j<i;j++)c.add(ids[picked[i]][picked[j]]);if(c.size<9){genericAdmitted++;return;}
   const q=[...c].slice(0,9);for(let i=0;i<q.length;i++)for(let j=0;j<i;j++){const a=q[i],b=q[j],tag=Math.min(a,b)+','+Math.max(a,b);if(A.has(a)&&A.has(b)||seen.has(tag))continue;seen.add(tag);const f=without(diff(labs[a],labs[b]),banned);if(f.length>1)poly.add(pack(f));}return;
  }
  for(let i=start;i<=pts.length-(target-picked.length);i++)grade([...picked,i],i+1);
 }
 grade(pinned,5);if(genericAdmitted)throw Error('generic positions admit target');
 const atoms=rootAtoms(R,[...poly]),miss=Array.from({length:k*h},(_,i)=>i).filter(i=>!sites.some(([a,b])=>a*h+b===i));
 const end=extendRootAtoms({h,k,miss,pinnedCount:5,omitCenter:skip,criticalSize:target,orderCap:target-1,a:atoms.map(p=>({polynomial:pack(p),sites:info.generic}))},R);
 return {i:info.i,subsets,target,genericAdmitted,distanceLabels:labs.length,tests:seen.size,polynomials:poly.size,atoms:atoms.length,final:end.length,maximum:end.reduce((a,v)=>Math.max(a,v.maximum),0),critical:end.filter(q=>q.maximum>=target)};
}
module.exports={genericPaletteFibers};
if(require.main===module)console.log(JSON.stringify(genericPaletteFibers(require('./six-continuous/'+Number(process.argv[2])+'-generic.json'))));
