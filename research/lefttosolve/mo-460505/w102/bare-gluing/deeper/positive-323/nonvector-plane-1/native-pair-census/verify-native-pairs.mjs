import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';

function scanPlanePairs(spec, exterior, first, blocked, selected) {
 const n=2187, base=exterior.required, rep=new Int16Array(n), neg=new Int16Array(n), small=new Uint8Array(81*81);
 for(let a=0;a<81;a++)for(let b=0;b<81;b++)small[a*81+b]=3*small[(a/3|0)*81+(b/3|0)]+(a+b)%3;
 const add=(a,b)=>small[(a%81)*81+b%81]+81*small[(a/81|0)*81+(b/81|0)];
 for(let x=0;x<n;x++){neg[x]=add(x,x);rep[x]=Math.min(x,neg[x]);}
 const sub=(a,b)=>add(a,neg[b]),initial=new Int16Array(n).fill(-1),ns=new Set(spec.certified_nonshort),enc=v=>v.reduce((a,b)=>a*3+b,0);
 initial[1]=0; const rec=spec.catalogue;
 for(const [a,b,c]of rec.specification){const tri=[[a,0],[b,0],[c,1]].map(([i,h])=>enc(rec.rows[i].concat((rec.phases[i]+h)%3)));
  const t=tri.reduce(add,0);for(const x of tri)for(const y of tri)if(x!==y){const d=rep[sub(x,y)];if(initial[d]>=0&&initial[d]!==t)throw Error('initial');initial[d]=t;}}
 for(let d=1;d<n;d++)if(initial[d]>0){ns.add(d);ns.add(rep[initial[d]]);}
 const outside=new Set(exterior.proven_outside),inside=new Set(base),arrows=Array.from({length:n},()=>[]);
 for(const v of first.replay_all)if(!v.terminal)arrows[v.point]=v.points.filter(z=>!inside.has(z)&&z!==v.point);
 const dirs=new Map();for(const x of base)for(const y of base){const d=sub(x,y);if(d&&d===rep[d]&&initial[d]<0){if(dirs.has(d))throw Error('overlapping root');dirs.set(d,[x,y]);}}
 if(dirs.size!==18)throw Error('incorrect required P1 incidence');
 const bit=(d,t)=>{const h=d*n+t;return !!(blocked[h>>3]&(1<<(h%8)));};
 const report={};
 for(const d of selected){
  const pair=dirs.get(d);if(!pair)throw Error('not a mandatory pair');const [x,y]=pair;
  const row={pair,all_signed_values:n,initial_rejections:0,new_exclusions:[],surviving:[]};
  for(let t=0;t<n;t++){
   const axes=[...new Set([d,rep[add(d,t)],rep[sub(d,t)]])];
   if(t===d||t===neg[d]||(t&&initial[rep[t]]===0)||axes.some(v=>bit(v,t)||(initial[v]>=0&&initial[v]!==t)||(!t&&ns.has(v)))){row.initial_rejections++;continue;}
   const sign=e=>axes.includes(e)?t:initial[e], P=[...base], S=new Set(P), actions=[];let terminal=null;
   function append(z,op){if(S.has(z))return;P.push(z);S.add(z);actions.push(op);
      if(outside.has(z))terminal=['outside',z];else if(P.length>27)terminal=['size',P.length];}
   for(let i=0;i<P.length&&!terminal;i++){
     const a=P[i];for(const z of arrows[a]){append(z,['point',a,z]);if(terminal)break;}
     for(let j=0;j<i&&!terminal;j++){const b=P[j],e=rep[sub(a,b)],s=sign(e);if(s>=0){const z=sub(s,add(a,b));append(z,['join',a,b,z]);}}
   }
   if(terminal)row.new_exclusions.push({t,axes,actions,terminal});else row.surviving.push(t);
  }
  report[d]=row;
 }
 return report;
}

function checkPlanePairProofs(catalogue, exterior, previous, rows) {
 const digits=x=>{const v=[];for(let j=0;j<7;j++){v.push(x%3);x=Math.floor(x/3);}return v;};
 const vector=Array.from({length:2187},(_,i)=>digits(i));
 const vectorSum=(...terms)=>{let z=0;for(let i=6;i>=0;i--)z=3*z+terms.reduce((s,x)=>s+vector[x][i],0)%3;return z;};
 const opposite=x=>vectorSum(x,x),subtract=(x,y)=>vectorSum(x,opposite(y)),canonical=x=>Math.min(x,opposite(x));
 const phys=(i,w)=>catalogue.rows[i].concat((catalogue.phases[i]+w)%3).reduce((a,b)=>3*a+b,0);
 const table=new Map([[1,0]]);for(const [i,j,k]of catalogue.specification){
   const v=[phys(i,0),phys(j,0),phys(k,1)],t=vectorSum(...v);for(const a of v)for(const b of v)if(a!==b){
     const dir=canonical(subtract(a,b));if(table.has(dir)&&table.get(dir)!==t)throw Error('inconsistent native incidence');table.set(dir,t);}}
 if(table.size!==109)throw Error('wrong native incidence');
 const inside=new Set(exterior.required),outside=new Set(exterior.proven_outside),previousRows=new Map(previous.replay_all.filter(x=>x.terminal===null).map(x=>[x.point,new Set(x.points)]));
 let joins=0,implications=0;const cellSet=new Set(),orbitSet=new Set();
 for(const row of rows){
   const [d,t]=row.source;if(t!==row.t)throw Error('wrong sum');
   const possible=[];for(const a of inside)for(const b of inside)if(subtract(a,b)===d)possible.push([a,b]);
   if(possible.length!==1)throw Error('root difference lacks unique signed physical pair');
   const [a,b]=possible[0],c=subtract(t,vectorSum(a,b));if(a===c||b===c)throw Error('degenerate');
   const axes=new Set([canonical(subtract(a,b)),canonical(subtract(a,c)),canonical(subtract(b,c))]);
   if(axes.size!==row.axes.length||row.axes.some(k=>!axes.has(k)))throw Error('three-arm mismatch');
   const augmented=new Map(table);for(const dir of axes){if(augmented.has(dir)&&augmented.get(dir)!==t)throw Error('case already contradicts native');augmented.set(dir,t);}
   const P=new Set(inside);
   for(const op of row.actions){const i=op[1],j=op[2];let z;
    if(op[0]==='join'){
     if(i===j||!P.has(i)||!P.has(j))throw Error('join lacks its pair');
     const e=canonical(subtract(i,j)),s=augmented.get(e);z=op[3];
     if(s===undefined||vectorSum(i,j,z)!==s)throw Error('unverified join');joins++;
    }else if(op[0]==='point'){
     z=j;if(!P.has(i)||!previousRows.get(i)?.has(z))throw Error('unsupported point consequence');implications++;
    }else throw Error('unknown proof instruction');
    if(P.has(z))throw Error('repeated proof point');P.add(z);
   }
   if(row.terminal[0]==='outside'){if(!P.has(row.terminal[1])||!outside.has(row.terminal[1]))throw Error('not exterior');}
   else if(row.terminal[0]==='size'){if(P.size!==row.terminal[1]||P.size<=27)throw Error('not oversized');}
   else throw Error('invalid exclusion');
   const id=[...axes].sort((a,b)=>a-b).join('.')+'='+t;
   if(orbitSet.has(id))throw Error('duplicate signed orbit');orbitSet.add(id);
   for(const e of axes)cellSet.add(2187*e+t);
 }
 return {orbit_families:orbitSet.size,forbidden_cells:cellSet.size,physical_joins:joins,prior_point_implications:implications};
}

const root='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323';
const plane=root+'/nonvector-plane-1', shr=root+'/short-domain';
const read=p=>JSON.parse(fs.readFileSync(p));
const hash=b=>createHash('sha256').update(b).digest('hex');
const firstPacked=read(plane+'/first-census.json');
const raw=inflateSync(Buffer.from(firstPacked.data,'base64'));assert.equal(hash(raw),firstPacked.sha256);
const first=JSON.parse(raw),spec=read(plane+'/conditional-39/signed-input-39.json'),ext=read(shr+'/p1-verified-outside-520.json');
const output=read(plane+'/native-pair-census/all-eighteen.json');
const bits=Buffer.alloc(Math.ceil(2187*2187/8));
const masks=['nonvector','bose','pencil','symmetric','implication','conditional'].map(s=>s+'-forbidden-sums.json').concat('signed-singleton-union.json');
for(const path of masks){const v=read(shr+'/'+path),b=inflateSync(Buffer.from(v.bitmask_zlib_base64,'base64'));assert.equal(hash(b),v.bitmask_sha256);assert.equal(bits.length,b.length);for(let i=0;i<b.length;i++)bits[i]|=b[i];}
for(const d of [750,778,806]){const h=d*2187+28;bits[h>>3]|=1<<(h%8);}
const pop=x=>x?1+pop(x&(x-1)):0;assert.equal(bits.reduce((a,b)=>a+pop(b),0),output.initial_forbidden_cells);
const rep=scanPlanePairs(spec,ext,first,bits,output.partitions.map(x=>x.direction));
const part=Object.entries(rep).map(([d,q])=>({direction:+d,pair:q.pair,static_excluded:q.initial_rejections,new_rejections:q.new_exclusions.map(x=>x.t),surviving:q.surviving}));
assert.deepEqual(part,output.partitions);
const audit=checkPlanePairProofs(spec.catalogue,ext,first,output.new_certificates);assert.deepEqual(audit,output.independent_replay);
const keys=new Set(output.new_certificates.map(v=>v.axes.join('.')+'='+v.t));
for(const q of Object.values(rep))for(const t of q.new_exclusions){assert(keys.has(t.axes.slice().sort((a,b)=>a-b).join('.')+'='+t.t));}
for(const q of output.new_certificates)for(const d of q.axes){const h=2187*d+q.t;assert.equal(bits[h>>3]&(1<<(h%8)),0);bits[h>>3]|=1<<(h%8);}
assert.equal(bits.reduce((a,b)=>a+pop(b),0),output.forbidden_cells_after_union);console.log(JSON.stringify(audit));
