'use strict';
function mod(x,p){return (x%p+p)%p;}
function inverse(x,p){for(let i=1;i<p;i++)if(mod(i*x,p)===1)return i;throw Error('nonunit');}
function projective(v,p){
 const u=v.map(x=>mod(x,p)),a=u.find(x=>x!==0);
 return u.map(x=>2*a>p?mod(-x,p):x).join(',');
}
function lowerSheet(p,lambda,t){
 const pm=x=>mod(x,p)===1||mod(x,p)===p-1;
 const hard=(a,d)=>pm(d)&&(pm(a)||pm(a*d-t));
 const rich=(a,d)=>!pm(d)&&!pm(a)&&!pm(a*d-t);
 const key=(a,d)=>mod(a,p)+p*mod(d,p);
 const moves=new Map(),used=new Set();let starts=0,longest=0;
 for(const e of [1,-1])for(let a=0;a<p;a++){
   if(!hard(a,e))continue;
   starts++;
   let x=a,d=e;const path=[[x,d]],steps=[];
   function shift(dx,dy){
     steps.push(dx===1?'LT':dx===-1?'LV':dy===1?'RT':'RV');
     x=mod(x+dx,p);d=mod(d+dy,p);path.push([x,d]);
   }
   if(a!==0&&!pm(a)){
     while(!rich(x,d)&&path.length<=4)shift(0,e);
   }else{
     const h=a===0?6:5;
     for(let j=2;j<=h;j++)shift(0,e);
     const dir=a===p-1?-1:1;
     while(!rich(x,d)&&path.length<13)shift(dir,0);
   }
   if(!rich(x,d))throw Error('no endpoint');
   for(const v of path){
     const k=key(...v);if(used.has(k))throw Error('intersecting paths');used.add(k);
   }
   longest=Math.max(longest,steps.length);
   moves.set(key(...path[0]),['I',steps[0]]);
   for(let i=1;i<steps.length;i++)moves.set(key(...path[i]),['RS',steps[i]]);
   moves.set(key(...path.at(-1)),['RS','LS']);
 }
 const targets=new Set();
 for(let x=0;x<p;x++)for(let y=0;y<p;y++){
   const a=mod(lambda*x,p),b=mod(lambda*(x*y-t),p),c=lambda,d=mod(lambda*y,p);
   const images={I:[a,b,c,d],RS:[b,-a,d,-c],LS:[-c,-d,a,b],RT:[a,a+b,c,c+d],
     RV:[a,b-a,c,d-c],LT:[a+c,b+d,c,d],LV:[a-c,b-d,c,d]};
   for(const step of moves.get(key(x,y))??['I',pm(y)?'LS':'RS']){
     const v=images[step];if(mod(v[0]*v[3]-v[1]*v[2]-c*c*t,p))throw Error('determinant');
     const k=projective(v,p);if(targets.has(k))throw Error('duplicate image');targets.add(k);
   }
 }
 return {starts,longest,targets:targets.size};
}
function match(edges){
 const mate=new Map();
 function extend(k,seen){
   for(const v of edges[Math.floor(k/2)]){
     if(seen.has(v))continue;seen.add(v);
     if(!mate.has(v)||extend(mate.get(v),seen)){mate.set(v,k);return true;}
   }
   return false;
 }
 let count=0;for(let i=0;i<2*edges.length;i++)if(extend(i,new Set()))count++;
 return count;
}
function finiteBare(p,c){
 const edges=[];
 for(let a=0;a<p;a++)for(let d=0;d<p;d++){
   const b=mod((a*d-1)*inverse(c,p),p);
   const vertices=[[a,b,c,d],[a,a+b,c,c+d],[a,b-a,c,d-c],[a+c,b+d,c,d],
     [a-c,b-d,c,d],[b,-a,d,-c],[-c,-d,a,b]];
   edges.push([...new Set(vertices.map(v=>projective(v,p)))]);
 }
 return {p,c,sources:edges.length,closed:new Set(edges.flat()).size,matched:match(edges)};
}
function rowSlice(p,u,h,lambda){
 const edges=[];
 for(let a=0;a<p;a++){
   const b=mod((lambda-u*a)*inverse(h,p),p);
   edges.push([[a,b],[a,a+b],[a,b-a],[b,-a]].map(v=>projective(v,p)));
 }
 if(match(edges)!==2*p)throw Error('row affine pair');
}
function modTwo(){
 const group=[];
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++)
   if(mod(a*d-b*c,2)===1)group.push([a,b,c,d]);
 const cases=[];
 for(let bits=1;bits<16;bits++){
   const [e,f,g,h]=[0,1,2,3].map(i=>bits>>i&1),det=mod(e*h-f*g,2);
   for(let l=0;l<=1;l++){
     const X=group.filter(([a,b,c,d])=>mod(e*a+f*c+g*b+h*d,2)===l);
     const edges=X.map(([a,b,c,d])=>[[a,b,c,d],[b,-a,d,-c],[a,a+b,c,c+d]]
         .map(v=>v.map(z=>mod(z,2)).join(',')));
     const size=match(edges);
     if((size===2*X.length)!==(l===det))throw Error('mod-two classification');
     cases.push({bits,det,l,source:X.length,size});
   }
 }
 return cases.length;
}
function fullrank(p,t){
 const X=[],N=[],hs=new Map();for(let a=0;a<p;a++){let d=mod(1-a,p);
   for(let b=0;b<p;b++)for(let c=0;c<p;c++)if(mod(a*d-b*c,p)===t)X.push([a,b,c,d]);}
 for(const [a,b,c,d]of X){const edges=[[a,b,c,d],[b,-a,d,-c],[a,a+b,c,c+d],[a,b-a,c,d-c]];
   N.push(edges.map(v=>projective(v,p)));
 }
 const m=match(N);return {p,t,x:X.length,n:new Set(N.flat()).size,m};
}
function genericFull(p,t){
 const pm=x=>mod(x,p)===1||mod(x,p)===p-1;
 if(p<11)throw Error('generic section needs p>=11');
 const blocked=new Set(),assigned=new Set(),extra=new Map();
 // Use the representative 1..(p-1)/2 of each nonzero c modulo sign.
 for(let c=1;c<=(p-1)/2;c++)for(let a=0;a<p;a++){
   if(c!==2||!pm(c+t*inverse(c,p))||![1,3,p-1,p-3].includes(a))continue;
   const e=[1,-1].find(e=>[2,p-2].includes(mod(e-a,p)));
   const d=mod(e-a,p),b=mod((a*d-t)*inverse(c,p),p);
   const label=projective([b,-a,d,-c],p);if(assigned.has(label))throw Error('overlap');assigned.add(label);
   extra.set(c*p+a,e);
 }
 function use(v){const key=projective(v,p);if(assigned.has(key))throw Error('repeated marked target');assigned.add(key);}
 let size=0;
 for(let a=1;a<p;a++)if(pm(a+t*inverse(a,p))){
   // Fix trace +1 as the projective sign, and use every upper b.
   const d=mod(t*inverse(a,p),p);if(mod(a+d,p)!==1)continue;
   for(let b=0;b<p;b++){use([a,b,0,d]);const y=[b,-a,d,0];use(y);blocked.add(projective(y,p));size++;}
 }
 for(let c=1;c<=(p-1)/2;c++)for(let a=0;a<p;a++){
   const candidates=[];
   for(const e of [1,-1]){
     const d=mod(e-a,p),b=mod((a*d-t)*inverse(c,p),p);
     const vs=[0,1,-1].map(i=>[a,b+i*a,c,d+i*c]).filter(x=>!blocked.has(projective(x,p)));
     candidates.push(vs);if(extra.get(c*p+a)!==e)candidates.push(vs);size++;
   }
   // At most four requests and six ordered positions in this single cycle.
   const taken=new Set(),chosen=[];
   function place(i){
     if(i===candidates.length)return true;
     for(const v of candidates[i]){
       const k=projective(v,p);if(taken.has(k))continue;taken.add(k);chosen.push(v);
       if(place(i+1))return true;chosen.pop();taken.delete(k);
     }
     return false;
   }
   if(!place(0))throw Error('unmatched column');for(const v of chosen)use(v);
 }
 if(assigned.size!==2*size)throw Error('rank count');return assigned.size;
}
function fullChecks(){
 const small=[3,5,7].flatMap(p=>Array.from({length:p-1},(_,i)=>fullrank(p,i+1)));
 if(small.some(a=>a.p===7&&a.m!==2*a.x))throw Error('seven');
 let count=0,total=0;
 for(const p of [11,13,17,19,23,29,31,37,41])for(let t=1;t<p;t++){count++;total+=genericFull(p,t);}
 return {small,count,total};
}

function check(){
 const small=[3,5,7,11].flatMap(p=>Array.from({length:(p-1)/2},(_,i)=>finiteBare(p,i+1)));
 for(const a of small)if((a.matched===2*a.sources)!==(a.p>=7))throw Error('small sheet');
 if(small[0].closed!==12||small[1].closed!==46||small[2].closed!==46)throw Error('small obstruction');
 let cases=0,targets=0,maxStarts=0,maxPath=0,rows=0;
 for(const p of [13,17,19,23,29,31,37,41])for(let t=1;t<p;t++){
   const r=lowerSheet(p,1,t);cases++;targets+=r.targets;maxStarts=Math.max(maxStarts,r.starts);maxPath=Math.max(maxPath,r.longest);
 }
 for(const p of [5,7,11,13,17,19,23,29,31])for(let u=0;u<p;u++)for(let h=1;h<p;h++){
   rowSlice(p,u,h,1);rows++;
 }
 return {cases,targets,maxStarts,maxPath,rows,modTwo:modTwo(),fullRank:fullChecks(),small};
}
if(require.main===module)console.log(JSON.stringify(check()));
module.exports={match,lowerSheet,finiteBare,rowSlice,check};
