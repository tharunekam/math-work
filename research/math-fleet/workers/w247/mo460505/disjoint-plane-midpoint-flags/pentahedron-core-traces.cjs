'use strict';
const assert=require('node:assert/strict');
const {sixtyFive}=require('./pentahedron-equality-geometry.cjs');
const {models}=require('./pasch-cone-fillings.cjs');
const {markedPlaneTables}=require('./seven-direction-star.cjs');

function universalCore(ref,tables){
 const vertices=[0,1,2,3,4],P=ref.P.map(h=>h.slice(0,9)),H=ref.H.map(h=>h.slice(0,7)),all=[...P,...H];
 const bit=p=>1<<p,mask=a=>a.reduce((v,p)=>v|bit(p),0);
 const host=all.map(mask),lines=ref.lines.filter(l=>l.every(p=>p<25)),lineSet=new Set(lines.map(mask));
 const pointed=new Set();for(const table of tables)for(let a=0;a<7;a++)for(let b=a+1;b<7;b++){const c=table.t[a][b];if(c>b&&c<7)pointed.add([a,b,c].join(','));}
 const optionalForms=[...pointed].map(s=>s.split(',').map(Number));
 assert.equal(tables.length,300);assert.equal(optionalForms.length,8);
 const allowed=all.map((A,i)=>{const B=new Set(lines.filter(l=>l.every(x=>A.includes(x))).map(mask));
  if(i>=5){const raw=[...A.slice(1,4),A[0],...A.slice(4)];for(const f of optionalForms)B.add(mask(f.map(x=>raw[x])));}
  return B;});
 const count=m=>{let s=m;s-=s>>>1&0x55555555;s=(s&0x33333333)+(s>>>2&0x33333333);return ((s+(s>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
 function valid(M){
  for(const [i,A] of host.entries()){
   const v=M&A, q=count(v);
   if(q>3||q===3&&!allowed[i].has(v))return false;
  }
  return true;
 }
 const complete=Array.from({length:25},()=>new Int32Array(25));
 for(const [a,b,c] of lines){complete[a][b]=complete[b][a]=bit(c);complete[a][c]=complete[c][a]=bit(b);complete[b][c]=complete[c][b]=bit(a);}
 function extend(M,i){
  let N=M,add=bit(i);
  while(add){const x=add&-add;add^=x;if(N&x)continue;
   if(x<bit(i))return -1;
   const a=31-Math.clz32(x);for(let s=N;s;s&=s-1) add|=complete[a][31-Math.clz32(s&-s)]&~N;
   N|=x;if(!valid(N))return -1;
  }return N;
 }
 const perms=a=>a.length?a.flatMap((v,i)=>perms(a.filter((_,j)=>j!==i)).map(q=>[v,...q])):[[]];
 const maps=perms(vertices).map(p=>{const row=[];
  ref.E.forEach(([a,b],h)=>row[h]=ref.E.findIndex(e=>e.includes(p[a])&&e.includes(p[b])));
  for(let t=0;t<10;t++)for(let u=t+1;u<10;u++)if(ref.disjoint(t,u))row[ref.prod(t,u)]=ref.prod(row[t],row[u]);
  return row;});
 const trans=(M,p)=>{let im=0;for(let v=M;v;v&=v-1)im|=bit(p[31-Math.clz32(v&-v)]);return im;};
 const allTraces=new Map(),representatives=[],hist={};
 function next(M,start){
   if(!allTraces.has(M)){
    const orbit=new Set(maps.map(p=>trans(M,p)));
    const id=representatives.length;for(const q of orbit)allTraces.set(q,id);
    const s=count(M);hist[s]=(hist[s]||0)+orbit.size;representatives.push({M,size:orbit.size});
   }
   for(let i=start;i<25;i++)if(!(M&bit(i))){const N=extend(M,i);if(N>=0)next(N,i+1);}
 }
 next(0,0);return {representatives,hist,host,lines:lines.map(mask),maps};
}

function allExtensions(ref,M,model) {
 const points=Array.from({length:25},(_,i)=>i).filter(i=>M&(1<<i)),k=points.length;
 if(k>13)return [];
 const host=[...ref.P.map(h=>h.slice(0,9)),...ref.H.map(h=>h.slice(0,7))];
 const hs=host.map(H=>H.filter(v=>points.includes(v)).map(v=>points.indexOf(v))), names=Array.from({length:13},(_,i)=>i);
 const mandatory=hs.filter(a=>a.length===3);
 const deficient=hs.map((r,h)=>({r,h})).filter(v=>v.r.length===2);
 const person=[],found=new Map();
 function visit(ds){
  if(ds===deficient.length){
   const lines=[...mandatory,...person.map((j,i)=>[...deficient[i].r,k+j])];
   function search(im,inv){
    let change=true;
    while(change){change=false;
      for(const l of lines)for(let i=0;i<3;i++){
        const [a,b,c]=[l[i],l[(i+1)%3],l[(i+2)%3]];
        if(im[a]<0||im[b]<0)continue;
        const p=model.op[im[a]][im[b]];
        if(im[c]===p)continue;if(im[c]>=0||inv[p]>=0)return null;
        im[c]=p;inv[p]=c;change=true;
      }
    }
    if(im.every(v=>v>=0)){
      const tab=model.lines.map(l=>l.map(x=>im.indexOf(x)).sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
      const key=tab.map(l=>l.join('.')).join(',');
      if(!found.has(key))found.set(key,{points,tab,deficient:deficient.map((d,i)=>[d.h,k+person[i]])});
      return null;
    }
    let best=-1,score=-1;
    for(const v of names)if(im[v]<0){
      let s=0;for(const l of lines)if(l.includes(v))s+=1+12*l.filter(x=>im[x]>=0).length;
      if(s>score){best=v;score=s;}
    }
    for(const x of names)if(inv[x]<0){const ii=[...im],jj=[...inv];ii[best]=x;jj[x]=best;search(ii,jj);}
    return null;
   }
   search(names.map(()=>-1),names.map(()=>-1));
   return;
  }
  const d=deficient[ds],used=person.length?Math.max(...person)+1:0;
  for(let j=0;j<Math.min(used+1,13-k);j++){
   let ok=true;
   for(let a=0;a<ds;a++)if(person[a]===j){
    const e=deficient[a];
    if(e.h<5||d.h<5||ref.disjoint(e.h-5,d.h-5)||e.r.some(p=>d.r.includes(p))){ok=false;break;}
   }
   if(!ok)continue;person.push(j);visit(ds+1);person.pop();
  }
  return null;
 }
 visit(0);return [...found.values()];
}
function main(){
 const ref=sixtyFive('triangle'), tables=models.flatMap(m=>markedPlaneTables(m)), q=universalCore(ref,tables);
 const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
 assert.deepEqual(q.hist,{0:1,1:25,2:210,3:870,4:2005,5:2733,6:2430,7:1625,8:810,9:400,10:140,11:90,12:5,13:15,15:1});
 assert.equal(q.representatives.length,160);
 for(const m of models)for(const pasch of m.pasches){
   const core=new Set(pasch.flat()),nine=new Set(core);
   for(const a of core)for(const b of core)if(a!==b)nine.add(m.op[a][b]);
   assert.equal(core.size,6);assert.equal(nine.size,9);
   assert.equal(m.lines.filter(line=>line.every(p=>nine.has(p))).length,8);
 }
 const diagonalTables=tables.filter(t=>t.t[4][5]===6);
 assert.equal(diagonalTables.length,20);
 assert.ok(markedPlaneTables(models[0]).every(t=>t.t[4][5]!==6));
 const rows=[];
 for(const r of q.representatives)if(pop(r.M)>=10){
   const k=pop(r.M), ext=models.map(m=>allExtensions(ref,r.M,m));
   const compulsory=q.host.slice(5).filter(H=>(r.M&(H&~1023))===(H&~1023)).length;
   if(ext.some(a=>a.length)){
     assert.equal(r.M&1023,0);
     assert.ok(ext.flat().every(e=>new Set(e.deficient.map(d=>d[1])).size===13-k));
   }
   rows.push([k,r.size,compulsory,...ext.map(a=>a.length)]);
 }
 rows.sort((a,b)=>a[0]-b[0]||a[2]-b[2]||a[3]-b[3]||a[4]-b[4]);
 assert.deepEqual(rows,[[10,20,0,0,0],[10,60,2,0,0],[10,60,2,2,10],[11,60,3,0,1],[11,30,4,0,4],[12,5,4,0,0],[13,15,6,0,0],[15,1,10,0,0]]);
 return {orbits:q.representatives.length, coreLineCount:q.lines.length, cardinalityCounts:q.hist,
   highTraces:rows, maximumOtherPlaneCoreSize:11, maximumCyclicCoreSize:10, maximumWithAtMostOneNoncyclicCompanion:9};
}
if(require.main===module)console.log(JSON.stringify(main(),null,2));
module.exports={universalCore,allExtensions,main};
