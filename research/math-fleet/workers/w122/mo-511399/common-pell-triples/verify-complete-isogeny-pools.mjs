import fs from 'node:fs';
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import base from '../cremona-origins/common-origin-gcd.cjs';
import census from '../cremona-origins/cremona-origin-census.cjs';
const {gcd,rational,compatibleSubsets}=base,{fiveCharts}=census;
function parseList(str){return str==='[]'?[]:str.slice(1,-1).split(',').map(BigInt)}
function isqrt(n){if(n<0n)throw Error('Negative square root');if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
function getRoots(cf,points){const [a1,a2,a3,a4,a6]=cf,b2=a1*a1+4n*a2,b4=a1*a3+2n*a4,b6=a3*a3+4n*a6;
  const cubic=x=>((x+b2)*x+8n*b4)*x+16n*b6;
  for(const x of points){const z=4n*x;if(cubic(z)!==0n)continue;const b=z+b2,c=b*z+8n*b4,D=b*b-4n*c;if(D<=0n)return null;const u=isqrt(D);if(u*u!==D||(u-b)%2n)return null;const roots=[z,(u-b)/2n,(-u-b)/2n].sort((a,b)=>a<b?-1:1);if(roots.some(e=>cubic(e)))throw Error('Invalid two torsion roots');return roots}
  return null;
}

function coverSources(input) {
 const splitIndex=new Map();
 const counts={lines:0,split:0,sources:0,smallSources:0,forward:0,preimage:0,lookups:0,uniqueDirect:0,rationalPool:0,compatible:Array(7).fill(0)}, charts=[], fours=[];
 const log={modelsWithNewPoints:0,modelsWithPreimages:0};
 const sqrtok=n=>n>=0n&&isqrt(n)**2n===n;
 function compare(x,y){return x<y?-1:x>y?1:0;}
 function kernel(A,B,C,x){return ((x+A)*x+B)*x+C;}
 function allRoots(A,B,C){
   const abs=x=>x<0n?-x:x, limit=2n+abs(A)+abs(B)+abs(C), cuts=new Set([-limit,limit]);
   const d=A*A-3n*B;if(d>0n){const h=isqrt(d);for(const t of [(-A-h)/3n,(-A+h)/3n])for(let i=-3n;i<=3n;i++)if(abs(t+i)<limit)cuts.add(t+i);}
   const v=[...cuts].sort(compare),a=new Set;for(let i=0;i<v.length;i++){
    let r=v[i],fr=kernel(A,B,C,r);if(!fr)a.add(r);if(i===0)continue;let l=v[i-1],fl=kernel(A,B,C,l);
    if(fl*fr>=0n)continue;while(r-l>1n){const t=l+(r-l)/2n,f=kernel(A,B,C,t);if(!f){a.add(t);break;}if((f>0n)===(fl>0n))l=t;else r=t;}
   }return [...a].sort(compare);
 }
 function row(line){const [label,as,xv]=line.split(' '),cf=parseList(as),xs=parseList(xv),[a1,a2,a3,a4,a6]=cf;return{label,cf,xs,A:a1*a1+4n*a2,B:8n*(a1*a3+2n*a4),C:16n*(a3*a3+4n*a6)};}
 function add(out,n,d=1n){const a=rational(n,d);out.set(String(a),a);}
 function transferPoint(trg,srcRoots,n,d){const [a,b,c]=srcRoots,[j,k,l]=trg.roots;const u=b-a,v=k-j;return rational(j*u*d+v*(n-a*d),u*d);}
 const lines=input.trimEnd().split('\n');counts.lines=lines.length;
 for(const line of lines){const {label,cf,xs}=row(line),cl=label.replace(/[0-9]+$/,'');const roots=getRoots(cf,xs);if(!roots)continue;
  counts.split++;const model={label,roots,points:new Map,initial:0,preimages:0};for(const x of xs)add(model.points,4n*x);model.initial=model.points.size;model.native=new Set(model.points.keys());
  if(!splitIndex.has(cl))splitIndex.set(cl,[]);splitIndex.get(cl).push(model);
 }
 function addTo(model,srcRoots,n,d,pre){
   const [x,v]=transferPoint(model,srcRoots,n,d),key=String([x,v]);if(pre&&!model.native.has(key))model.preimages++;
   add(model.points,x,v);
 }
 for(const line of lines){const label=line.split(' ',1)[0],cl=label.replace(/[0-9]+$/,'');const family=splitIndex.get(cl);if(!family||line.endsWith(' []'))continue;
  const {xs,A,B,C}=row(line);if(!xs.length)continue;let roots=[];for(const x of xs)if(kernel(A,B,C,4n*x)===0n)roots.push(4n*x);
  if(roots.length!==1){if(roots.length>=2)continue;roots=allRoots(A,B,C);}
  if(roots.length!==1)continue;const e=roots[0],L=3n*e+A,H=3n*e*e+2n*A*e+B;
  const origDis=(A+e)**2n-4n*(B+e*(A+e));if(sqrtok(origDis)||H<=0n||!sqrtok(H))continue;
  const q=isqrt(H),sr=[0n,L-2n*q,L+2n*q].sort(compare);
  const targets=family.filter(m=>{const [a,b,c]=m.roots,[f,g,h]=sr;const t=rational(b-a,g-f);return (b-a)*(h-f)===(c-a)*(g-f)&&sqrtok(t[0])&&sqrtok(t[1]);});
  if(targets.length!==1)throw Error('quotient target '+label+' '+targets.length);
  counts.sources++;if(xs.length<8)counts.smallSources++;const m=targets[0];
  for(const x of xs){const z=4n*x-e;if(!z)continue;counts.lookups++;
   const q2=z*z+L*z+H,Y2=z*q2;if(!sqrtok(Y2))throw Error('source curve square');
   addTo(m,sr,q2,z,false);counts.forward++;
   if(!sqrtok(q2))continue;for(const w of [2n*z+L+2n*isqrt(q2),2n*z+L-2n*isqrt(q2)]){if(w===0n)continue;
    if(w*((w-L)**2n-4n*H)!==4n*z*w*w||!sqrtok(4n*z*w*w))throw Error('dual preimage');
    addTo(m,sr,w,1n,true);counts.preimage++;}
  }
 }
 for(const models of splitIndex.values())for(const m of models){
  if(m.initial===m.points.size)continue;log.modelsWithNewPoints++;if(m.preimages)log.modelsWithPreimages++;
  const roots=m.roots,inputs=[...m.points.values()];counts.uniqueDirect+=inputs.length;
  const b=-(roots[0]+roots[1]+roots[2]),c=roots[0]*roots[1]+roots[1]*roots[2]+roots[0]*roots[2],first=new Map(m.points),all=new Map(),affine=[];
  for(const [n,d] of inputs){const z=isqrt(d),v=roots.reduce((a,e)=>a*(n-e*d),1n),y=isqrt(v);
   if(z*z!==d||y*y!==v)throw Error('transport not rational');affine.push([n,d,z,y]);}
  for(let i=0;i<affine.length;i++){const [n,d,z,y]=affine[i];
    if(y){const s=3n*n*n+2n*b*n*d+c*d*d,t=2n*y*z;add(first,s*s*d-(b*d+2n*n)*t*t,d*t*t);}
    for(let j=0;j<i;j++){const [v,e,w,f]=affine[j],dif=n*e-v*d;
     for(const sy of [y*w**3n-f*z**3n,y*w**3n+f*z**3n]){const sd=z*w*dif,H=sd*sd;
      add(first,sy*sy*d*e-(b*d*e+n*e+v*d)*H,d*e*H);}
    }
  }
  for(const [n,d]of first.values()){add(all,n,d);for(let i=0;i<3;i++){const r=roots[i],D=n-r*d;if(!D)continue;
    add(all,r*D+d*(r-roots[(i+1)%3])*(r-roots[(i+2)%3]),D);}}
  for(const r of roots)add(all,r);
  const pool={roots,values:[...all.values()]};counts.rationalPool+=pool.values.length;
  const comp=compatibleSubsets(pool,6);for(let i=0;i<=6;i++)counts.compatible[i]+=comp.counts[i];
  if(comp.counts[4])fours.push(m.label);if(comp.counts[5])for(const q of fiveCharts(pool))charts.push({label:m.label,...q});
 }
 return {counts,log,fours,charts};
}
function allIsogenies(input,matrices){
 const compare=(a,b)=>a<b?-1:a>b?1:0,abs=a=>a<0n?-a:a,sq=n=>n>=0n&&isqrt(n)**2n===n;
 const kernel=(A,B,C,x)=>((x+A)*x+B)*x+C;
  function allRoots(A,B,C){
   const abs=x=>x<0n?-x:x, limit=2n+abs(A)+abs(B)+abs(C), cuts=new Set([-limit,limit]);
   const d=A*A-3n*B;if(d>0n){const h=isqrt(d);for(const t of [(-A-h)/3n,(-A+h)/3n])for(let i=-3n;i<=3n;i++)if(abs(t+i)<limit)cuts.add(t+i);}
   const v=[...cuts].sort(compare),a=new Set;for(let i=0;i<v.length;i++){
    let r=v[i],fr=kernel(A,B,C,r);if(!fr)a.add(r);if(i===0)continue;let l=v[i-1],fl=kernel(A,B,C,l);
    if(fl*fr>=0n)continue;while(r-l>1n){const t=l+(r-l)/2n,f=kernel(A,B,C,t);if(!f){a.add(t);break;}if((f>0n)===(fl>0n))l=t;else r=t;}
   }return [...a].sort(compare);
 }

 const counts={curves:0,split:0,changed:0,uniqueDirect:0,rationalPool:0,compatible:Array(7).fill(0),pairs:{},images:{}}, charts=[],fours=[];
 function add(store,n,d=1n){const q=rational(n,d);store.set(String(q),q);}
 function model(line){const [label,str,pts]=line.split(' '),cf=parseList(str),xs=parseList(pts),[a1,a2,a3,a4,a6]=cf;
  const A=a1*a1+4n*a2,B=8n*(a1*a3+2n*a4),C=16n*(a3*a3+4n*a6),roots=getRoots(cf,xs);
  const points=new Map();for(const x of xs)add(points,4n*x);return {label,str,cf,xs,A,B,C,roots,points,initial:points.size};}
 const fam=new Map();for(const line of input.trimEnd().split('\n')){const label=line.split(' ',1)[0],name=label.replace(/[0-9]+$/,'');if(!fam.has(name))fam.set(name,[]);fam.get(name).push(line);counts.curves++;}
 function sortedRoots(m){
  if(m.roots)return m.roots;for(const x of m.xs){const z=4n*x;if(kernel(m.A,m.B,m.C,z)===0n)return[z];}
  return allRoots(m.A,m.B,m.C);
 }
 function quarticRoots(m){const {A,B,C,roots}=m,g=s=>(((s+4n*A)*s+18n*B)*s+108n*C)*s+27n*(4n*A*C-B*B);
  const lim=2n+4n*abs(A)+18n*abs(B)+108n*abs(C)+27n*abs(4n*A*C-B*B),cuts=[-lim,...roots.map(x=>3n*x),lim],rr=[];
  for(let i=1;i<cuts.length;i++){let l=cuts[i-1],r=cuts[i],fl=g(l),fr=g(r);if(!fl||!fr)throw Error('singular quartic');if(fl*fr>0n)continue;
   while(r-l>1n){const j=l+(r-l)/2n,f=g(j);if(!f){rr.push(j);break;}if((f>0n)===(fl>0n))l=j;else r=j;}
  }return rr;}
 function match(raw,target,d){const [A,B,C]=raw,M=d*d,t=A-target.A*M;
   if(3n*t*t+6n*target.A*M*t+9n*target.B*M*M!==9n*B)return null;
   if(t**3n+3n*target.A*M*t*t+9n*target.B*M*M*t+27n*target.C*M**3n!==27n*C)return null;
   return [t,3n*M];}
 function edge(m,n,deg,params){let found;
  for(const q of params){const [p,A,B,C]=q;for(const d of deg===2?[1n,2n]:[3n,9n]){
    const l=match([A,B,C],n,d);if(l){if(found)throw Error('multiple maps');found=[p,...l];}}}
  if(!found)throw Error('unmatched edge '+m.label+' '+n.label+' '+deg);return found;
 }
 function transform(point,ed){const [n,d]=point,[p,t,M]=ed.info;let X,Y;
  if(ed.deg===2){const [e,L,H]=p,Z=n-e*d;if(!Z)return null;X=Z*Z+L*Z*d+H*d*d;Y=Z*d;}
  else {const [s,v,k]=p,Z=3n*n-s*d;if(!Z)return null;X=3n*Z**3n+18n*v*d*d*Z+12n*k*d**3n;Y=d*Z*Z;}
  return rational(3n*X+t*Y,M*Y);
 }
 for(const record of matrices.trimEnd().split('\n')){const [cond,id,idx,rep,as,ms]=record.split(' '),name=cond+id,l=fam.get(name);if(!l)throw Error('missing class '+name);
  if(!l.some(v=>{const a=v.split(' ');return getRoots(parseList(a[1]),parseList(a[2]))}))continue;
  const models=l.map(model),D=JSON.parse(ms),strs=as.slice(1,-1).match(/\[[^\]]+\]/g),order=strs.map(t=>models.find(m=>m.str===t));
  if(order.some(x=>!x)||order.length!==models.length)throw Error('matrix order');const E=order.map(()=>[]);
  for(let i=0;i<order.length;i++){const m=order[i];if(m.roots)counts.split++;
   const two=sortedRoots(m).map(e=>{const L=3n*e+m.A,H=3n*e*e+2n*m.A*e+m.B;return[[e,L,H],-2n*L,L*L-4n*H,0n];});
   const three=m.roots&&D[i].includes(3)?quarticRoots(m).map(s=>{const u=s+m.A,v=s*s+2n*m.A*s+3n*m.B,k=s**3n+3n*m.A*s*s+9n*m.B*s+27n*m.C;return[[s,v,k],9n*u,-243n*v,-729n*k-1944n*u*v];}):[];
   for(let j=0;j<order.length;j++)if(D[i][j]===2||(D[i][j]===3&&order[j].roots&&m.roots)){
    const deg=D[i][j],info=edge(m,order[j],deg,deg===2?two:three);E[i].push({j,deg,info});}
  }
  for(let i=0;i<order.length;i++)for(let j=0;j<order.length;j++){const aim=order[j],dist=D[i][j];if(!aim.roots)continue;
   counts.pairs[dist]=(counts.pairs[dist]||0)+1;if(dist===1)continue;
   if(![2,3,4,6,8].includes(dist))throw Error('unexpected cyclic degree '+dist);
   let path=null;
   function find(at,remaining,p){if(at===j&&remaining===1){path=p;return;}for(const ed of E[at])if(!path&&remaining%ed.deg===0&&D[ed.j][j]===remaining/ed.deg)find(ed.j,remaining/ed.deg,[...p,ed]);}
   find(i,dist,[]);if(!path)throw Error('no path '+order[i].label+' '+aim.label+' '+dist);
   for(const x of order[i].xs){let point=[4n*x,1n];for(const e of path){point=transform(point,e);if(!point)break;}if(!point)continue;
    counts.images[dist]=(counts.images[dist]||0)+1;add(aim.points,...point);}
  }
  for(const m of order){if(!m.roots||m.points.size===m.initial)continue;counts.changed++;
   const roots=m.roots,inputs=[...m.points.values()];counts.uniqueDirect+=inputs.length;
  const b=-(roots[0]+roots[1]+roots[2]),c=roots[0]*roots[1]+roots[1]*roots[2]+roots[0]*roots[2],first=new Map(m.points),all=new Map(),affine=[];
  for(const [n,d] of inputs){const z=isqrt(d),v=roots.reduce((a,e)=>a*(n-e*d),1n),y=isqrt(v);
   if(z*z!==d||y*y!==v)throw Error('transport not rational');affine.push([n,d,z,y]);}
  for(let i=0;i<affine.length;i++){const [n,d,z,y]=affine[i];
    if(y){const s=3n*n*n+2n*b*n*d+c*d*d,t=2n*y*z;add(first,s*s*d-(b*d+2n*n)*t*t,d*t*t);}
    for(let j=0;j<i;j++){const [v,e,w,f]=affine[j],dif=n*e-v*d;
     for(const sy of [y*w**3n-f*z**3n,y*w**3n+f*z**3n]){const sd=z*w*dif,H=sd*sd;
      add(first,sy*sy*d*e-(b*d*e+n*e+v*d)*H,d*e*H);}
    }
  }
  for(const [n,d]of first.values()){add(all,n,d);for(let i=0;i<3;i++){const r=roots[i],D=n-r*d;if(!D)continue;
    add(all,r*D+d*(r-roots[(i+1)%3])*(r-roots[(i+2)%3]),D);}}
  for(const r of roots)add(all,r);
  const pool={roots,values:[...all.values()]};counts.rationalPool+=pool.values.length;
  const comp=compatibleSubsets(pool,6);for(let i=0;i<=6;i++)counts.compatible[i]+=comp.counts[i];
  if(comp.counts[4])fours.push(m.label);if(comp.counts[5])for(const q of fiveCharts(pool))charts.push({label:m.label,...q});
 }

 }
 return {counts,fours,charts};
}
const manifest=JSON.parse(fs.readFileSync(new URL('../cremona-origins/cremona-origin-results.json',import.meta.url)));
const expected=JSON.parse(fs.readFileSync(new URL('complete-isogeny-pools.json',import.meta.url)));
if(!process.argv[2])throw Error('Pass a checkout of the pinned Cremona ecdata repository');
const matrices=new Map(expected.matrices);
function read(path,sha){const data=fs.readFileSync(join(process.argv[2],path));assert.equal(createHash('sha1').update('blob '+data.length+'\0').update(data).digest('hex'),sha);return data.toString('ascii');}
for(let i=0;i<50;i++){
 const f=manifest.inputs[i],data=read(f.path,f.git_blob),name=f.path.split('/').at(-1).replace('intpts','allisog');
 const mat=read('allisog/'+name,matrices.get(name));assert.deepEqual(coverSources(data),expected.direct[i]);assert.deepEqual(allIsogenies(data,mat),expected.cyclic[i]);
}
console.log('Verified all 50 source and isogeny ranges.');
