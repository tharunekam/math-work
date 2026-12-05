import {readFileSync,writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {dirname,join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {prepare,propagatePoint} from './screen-bare-p1.mjs';
import {translatedFragmentScreen} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
import {findAmbientObstruction} from './ambient-generation.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
export function missingGridOptions(A,R,initial,absolute,allowed){
 const {plus,minus,axis,rep,neg}=A,N=2187,pts=new Set(R),groups=new Map(),lines=new Set();
 function orbit(d,t){return Math.min(d,rep[plus(d,t)],rep[minus(d,t)])*N+t;}
 for(let i=1;i<R.length;i++)for(let j=0;j<i;j++){
   const x=R[i],y=R[j],d=axis(x,y),t=initial.get(d);if(t===undefined||!t)continue;const z=minus(t,plus(x,y));if(!pts.has(z))continue;
   const L=[x,y,z].sort((a,b)=>a-b),k=L.join();if(lines.has(k))continue;lines.add(k);const o=orbit(d,t);if(!groups.has(o))groups.set(o,[]);groups.get(o).push(L);
 }
 const rows=[];
 for(const [key,Ls] of groups)if(Ls.length===2){
  const [U,V]=Ls,shifts=V.map(x=>minus(x,U[0])).filter(s=>U.every(x=>V.includes(plus(x,s))));if(shifts.length!==1)throw Error('ambiguous long-line translate');const h=shifts[0],d=rep[h],values=[],rejections={};
  for(let t=0;t<N;t++){
   const axes=[d,rep[plus(d,t)],rep[minus(d,t)]],k=minus(t,h),third=U.map(x=>plus(x,k)),grid=[...U,...V,...third];
   let why=null;if(!t||t===h||t===neg[h]||new Set(grid).size!==9||initial.get(rep[t])===0)why='degenerate-or-short';
   else if(axes.some(q=>initial.has(q)&&initial.get(q)!==t))why='bare-sign';
   else if(axes.some(q=>{const u=q*N+t;return absolute[u>>3]>>(u&7)&1;}))why='known-forbidden-cell';
   else if(third.some(x=>!allowed[x]))why='point-exterior';
   if(why)rejections[why]=(rejections[why]||0)+1;else values.push({t,third,axes});
  }
  rows.push({original_orbit:key,known_lines:Ls,translation:h,direction:d,values,rejections});
 }
 return rows;
}
export function screenGridRow(A,R,initial,abs,allowed,fragments,physical,glue,propagate,probe,clauses,g){
 const cond=Uint8Array.from(allowed,v=>v?0:2),out=[];
 const knownArea=new Set(R),p0=fragments[0][1];
 for(const v of g.values){
   const D=new Map(initial);for(const d of v.axes)D.set(d,v.t);
   const mandatory=[...new Set([...R,...v.third])];const q=propagate(null,mandatory,cond,abs,D,glue,A,()=>false);
   for(const [d,t] of q.signSteps)for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])D.set(e,t);
   let reason=q.terminal;
   if(!reason){
     const set=new Set([...D].map(([d,t])=>2187*Math.min(d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)])+t));
     const c=clauses.find(r=>r.cells.every(l=>set.has(l)));
     if(c)reason=['previous ambient clause',c.cells,c.witness];
   }
   if(!reason){const a=probe(A,[...D],1);if(a.witnesses.length)reason=['new ambient obstruction',a.witnesses[0]];}
   out.push({t:v.t,third:v.third,points:q.points,signed_steps:q.signSteps,terminal:reason});
 }
 return out;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [domain,census,manifest,output]=process.argv.slice(2),read=p=>JSON.parse(readFileSync(p)),c=prepare(),l=read(domain),A=c.A;
 const prior=read(census).survivors.filter(r=>[85,382,383,456,458,481].includes(r.period));if(prior.some(p=>l.required.every(x=>p.points.includes(x))))throw Error('Marked hull might be periodic');
 const unsigned=inflateSync(Buffer.from(l.zlib,'base64'));if(createHash('sha256').update(unsigned).digest('hex')!==l.sha256)throw Error('Wrong optional-point domain');
 const allowed=new Uint8Array(2187);for(const [p,_,reason] of JSON.parse(unsigned))if(!reason)allowed[p]=1;for(const x of l.required)allowed[x]=1;
 const src='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json';
 const mask=inflateSync(Buffer.from(read(src).bitmask_zlib_base64,'base64'));if(createHash('sha256').update(mask).digest('hex')!=='25844c402366d5525b036863500e6b0c738f8dbc83e12b1f1ae90c6715813048')throw Error('Wrong absolute mask');
 const mf=read(manifest),clauses=mf.blocks.flatMap(b=>read(join(dirname(manifest),b.path)).rows);if(createHash('sha256').update(JSON.stringify(clauses)).digest('hex')!==mf.canonical_sha256)throw Error('Wrong clause bank');
 const gg=translatedFragmentScreen(c.fragments,c.physical),probe=makeAmbientProbe(findAmbientObstruction,clauses.map(c=>c.witness.seed)),grids=missingGridOptions(A,l.required,c.initial,mask,allowed);
 const results=grids.map(g=>({grid:g,checked:screenGridRow(A,l.required,c.initial,mask,allowed,c.fragments,c.physical,gg,propagatePoint,probe,clauses,g)}));writeFileSync(output,JSON.stringify({seed:l.seed,original:l.required,results})+'\n');
}
