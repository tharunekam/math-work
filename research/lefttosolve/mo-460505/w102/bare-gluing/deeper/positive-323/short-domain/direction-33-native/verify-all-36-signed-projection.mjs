import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {rebuildNativeRows} from '../../template-bank/joint-independent/global-cap/native-quotient-enumeration.mjs';

export function independentProjection(G, originalSupports, catalogues, previous) {
 const {add,sub,rep,opp}=G,N=2187;
 const containing=new Int16Array(N).fill(-1);
 for(const [i,U] of originalSupports.entries())for(const x of U){
   if(containing[x]!==-1)throw Error('Native projective supports intersect.');
   containing[x]=i;
 }
 const classes=catalogues.map(read=>{
   const supported=Array.from({length:36},()=>new Set()),counts=new Uint32Array(36);
   read(({support,cells})=>{counts[support]++;for(const [d,t] of cells)if(t)supported[support].add(N*d+t);});
   return {supported,counts};
 });
 const bits=new Uint8Array(597872),fresh=new Uint8Array(597872),packed=[];
 let tested=0,absent=0;
 for(let d=1;d<N;d++)if(rep[d]===d)for(let t=1;t<N;t++){
   const h=rep[t];if(h===d)continue;
   const a=rep[add(d,t)],b=rep[sub(d,t)];if(Math.min(a,b)<d)continue;
   const possible=[d,a,b,h].map(q=>containing[q]).filter(q=>q>=0).sort((x,y)=>x-y);
   if(!possible.length)continue;tested++;
   const k=N*d+t;
   function missing(which){return possible.find(i=>!classes[which].supported[i].has(k));}
   const m1=missing(1),m2=missing(2);
   if(m1===undefined||m2===undefined)continue;absent++;
   for(const x of [d,a,b]){const j=N*x+t;bits[j>>3]|=1<<(j&7);}
   if(missing(0)!==undefined||previous[k>>3]>>(k&7)&1)continue;
   for(const x of [d,a,b]){const j=N*x+t;if(previous[j>>3]>>(j&7)&1)throw Error('Partial earlier signed orbit.');fresh[j>>3]|=1<<(j&7);}
   packed.push(d>>4,(d&15)*16+(t>>8),t&255,m1,m2);
 }
 return {tested,absent,bits,fresh,packed:Uint8Array.from(packed),rows:classes.map(c=>Array.from(c.counts))};
}


const geometry=function(){const N=2187,T=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);for(let a=0;a<N;a++)for(let b=0;b<N;b++)T[a*N+b]=(a+b)%3+3*T[(a/3|0)*N+(b/3|0)];const add=(a,b)=>T[N*a+b];for(let i=0;i<N;i++){opp[i]=add(i,i);rep[i]=Math.min(i,opp[i]);}const sub=(a,b)=>add(a,opp[b]);return{N,add,sub,opp,rep};};
const assemble=function assemble(G,absolute,prior,grade,marked,tables){const N=2187,{add,sub,rep,opp}=G;const mask=Uint8Array.from(absolute,(v,i)=>v|prior[i]);const mark=(d,t)=>{const k=N*d+t;mask[k>>3]|=1<<(k&7);};const U=grade.projective_nonshort_native_axes,allowed=grade.models.map(m=>new Set(m.possible_marked_orbits.map(([d,t])=>N*d+t)));const dirs=Array.from({length:N-1},(_,i)=>i+1).filter(x=>rep[x]===x);const H=new Set(tables[0].map(([d])=>d)),permits=new Set(tables.flatMap(T=>T.filter(([,t])=>t).map(([d,t])=>N*d+t)));for(const d of dirs)for(let t=1;t<N;t++){if(rep[t]===d)continue;const a=rep[add(d,t)],b=rep[sub(d,t)];if(d!==Math.min(d,a,b))continue;const L=[d,a,b,rep[t]],o=N*d+t;if((L.some(x=>U.includes(x))&&allowed.every(s=>!s.has(o)))||(L.some(x=>H.has(x))&&!permits.has(o))){mark(d,t);mark(a,t);mark(b,t);}}for(const [d,t] of marked.physical_evidence){mark(d,t);if(t){mark(rep[add(d,t)],t);mark(rep[sub(d,t)],t);}}return mask;};
const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));
const root='../../template-bank/joint-independent/global-cap/';
const absolute=read(root+'absolute-signed-635483-native-rechecked.json');
const models=read('./conditional-all-36-native-domains.json').models;
const initial=read(root+'native-36-rechecked-through-635429.json').signed_domains;
const domains=read(root+'native-36-original-survivor-bitmaps.json').supports;
const grade=read('./mandatory-35-signed-projection.json'),P1=read('./p1-conditional-consequences.json');
const quot=read('./fixed-host-quotient.json'),prior=read('../vector-1297-33-shared-pencil-mask.json');
const data=read('./all-36-signed-projection.json'),G=geometry();
const native=quot.catalogue.specification.map(([a,b,c])=>{
  const point=(i,up)=>3*quot.catalogue.rows[i].reduce((n,d)=>3*n+d,0)+(quot.catalogue.phases[i]+up)%3;
  const x=point(a,0),y=point(b,0),z=point(c,1);
  return [G.rep[G.sub(x,y)],G.rep[G.sub(y,z)],G.rep[G.sub(z,x)],G.rep[G.add(x,G.add(y,z))]];
});
const toBytes=obj=>inflateSync(Buffer.from(obj.bitmask_zlib_base64,'base64'));
const baseline=assemble(G,toBytes(absolute),toBytes(prior),grade,P1,quot.primary_tables);
const enumerate=accepted=>emit=>{
 const masks=domains.map((row,i)=>({...row,survivor_bitmap:accepted[i][2]}));
 return rebuildNativeRows(quot.catalogue,masks,Array.from({length:36},()=>new Set()),emit);
};
const run=independentProjection(G,native,[enumerate(initial),...models.map(m=>enumerate(m.accepted_original_signed_domains))],baseline);
const actual=[run.tested,run.absent,...run.rows.map(xs=>xs.reduce((a,b)=>a+b,0))];
const sha=a=>createHash('sha256').update(a).digest('hex');
if(JSON.stringify(actual)!==JSON.stringify([347592,326581,60185,21381,22545]) ||
   sha(run.bits)!==data.gross_sha256 || sha(run.fresh)!==data.comparison.fresh_sha256 ||
   sha(run.packed)!==data.comparison.packed_witness_sha256 ||
   !Buffer.from(run.packed).equals(Buffer.from(data.packed_base64,'base64'))) throw Error('Physical projection mismatch.');
console.log(JSON.stringify({tested:run.tested,gross_forbidden_orbits:run.absent,distinct_new_orbits:run.packed.length/5,new_signed_cells:3*run.packed.length/5,sha256:sha(run.fresh)}));
