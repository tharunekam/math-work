import {readFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
const dir=dirname(fileURLToPath(import.meta.url));
const read=x=>readFileSync(join(dir,x),'utf8');
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),lcm=(a,b)=>a/gcd(a,b)*b;
const norm=(x,y)=>x*x+x*y+y*y;
const tri=[...read('TriangularWordCatalogue.lean').matchAll(/⟨(\d+),\d+,(\d+),\[[^\]]+\],\[((?:\([-0-9]+,[-0-9]+\),?)+)\]⟩/g)].map(m=>({id:+m[1],rare:+m[2],points:[...m[3].matchAll(/\((-?\d+),(-?\d+)\)/g)].map(v=>[+v[1],+v[2]])}));
const models=new Map(tri.map(z=>[z.id,z.points]));
const rows=Array.from({length:10},(_,k)=>read('maps-'+String(k).padStart(2,'0')+'.jsonl').trim().split('\n').map(JSON.parse)).flat();
const capacity=new Map();
for(let p=0;p<94;p++)for(const m of read('../NineQuartetPage'+String(p).padStart(2,'0')+'.lean').matchAll(/def row(\d+) : Table :=\s*⟨\d+,(\d+),/g))capacity.set(+m[1],+m[2]);
const expected=read('triangle-chart-envelopes.jsonl').trim().split('\n').map(JSON.parse);
const stored=new Map(expected.map(z=>[z.id,z]));
const types=new Map(),diameters={},denominators={};
let count=0,coordinates=0,siteCount=0;
function turn([x,y]){return [-y,x+y]}
function conj([x,y]){return [x+y,-y]}
function canon(S){let best='';for(let rev=0;rev<2;rev++){let Q=rev?S.map(([x,y])=>[x+y,-y]):S.map(p=>p.slice());for(let r=0;r<6;r++){const q=Q.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const [x,y]=q[0];const T=JSON.stringify(q.map(([a,b])=>[a-x,b-y]));if(!best||T<best)best=T;Q=Q.map(([x,y])=>[-y,x+y]);}}return best;}
function into(A,B){if(A.length>B.length)return null;const R=new Set(B.map(v=>v+''));for(let invert=0;invert<2;invert++){let S=invert?A.map(conj):A.map(t=>t.slice());for(let k=0;k<6;k++){for(const b of B){const dx=b[0]-S[0][0],dy=b[1]-S[0][1];if(S.every(([x,y])=>R.has([x+dx,y+dy]+'')))return[invert,k,dx,dy];}S=S.map(turn);}}return null;}
function all(A,B){let result=new Map(),cache=new Map(B.map(([x,y],i)=>[x*128+y,i]));for(let rev=0;rev<2;rev++){let X=rev?A.map(([x,y])=>[x+y,-y]):A.map(p=>p.slice());for(let k=0;k<6;k++){for(const [x,y] of B){const a=x-X[0][0],b=y-X[0][1];let mask=0;for(const [u,v] of X){const key=(u+a)*128+(v+b),i=cache.get(key);if(i===undefined){mask=0;break;}mask|=1<<i;}if(mask)result.set(mask,[rev,k,a,b]);}X=X.map(([x,y])=>[-y,x+y]);}}return [...result].map(([mask,code])=>({mask,code}));}
function search(n,sets,minFloor){sets=sets.slice().sort((a,b)=>a.length-b.length);const max=(1<<n)-1;let best=n+1,w=[],hits=0,dead=0;let histogram={};function visit(mask,next,size){if(!sets.every(list=>list.some(x=>(x&mask)===x))){dead++;return;}hits++;histogram[size]=(histogram[size]||0)+1;if(size<best){best=size;w=[mask]}else if(size===best)w.push(mask);if(size===minFloor)return;for(let j=next;j<n;j++)visit(mask^(1<<j),j+1,size-1);}visit(max,0,n);return{best,w,hits,dead,histogram};}
for(const row of rows){
 if(!row.quartets.length||row.quartets[0][1]===151)continue;
 const n=capacity.get(row.id),quartets=[];
 for(let l=0;l<n;l++)for(let k=0;k<l;k++)for(let j=0;j<k;j++)for(let i=0;i<j;i++)quartets.push([i,j,k,l]);
 const known=new Map(),norms=new Set();
 for(const [pos,orbit,h] of row.quartets){
  const map=BigInt('0x'+h),P=Array.from({length:13},(_,i)=>models.get(orbit)[Number((map>>BigInt(4*i))&15n)]),slot=[0,1,2,3,4,5,6,7,8,...quartets[pos].map(i=>9+i)];
  const x=P[1][0]-P[0][0],y=P[1][1]-P[0][1],D=norm(x,y);norms.add(D);
  const normalized=P.map(([a,b])=>{a-=P[0][0];b-=P[0][1];return [a*(x+y)+b*y,b*x-a*y,D]});
  const third=normalized.slice(2,9).find(q=>q[1]!==0);assert(third,'collinear nine-core');
  normalized.forEach(([a,b,c],i)=>{if(third[1]<0){a+=b;b=-b};const h=gcd(gcd(Math.abs(a),Math.abs(b)),c),t=[a/h,b/h,c/h],old=known.get(slot[i]);assert(!old||String(t)===String(old),'inconsistent repetitions');known.set(slot[i],t)});
  count++;coordinates+=13;
 }
 assert(norms.size===1,'different baseline norm');
 const D=[...norms][0],den=[...known.values()].reduce((s,e)=>lcm(s,e[2]),1);
 const normalized=[...known.entries()].sort((a,b)=>a[0]-b[0]).map(([i,[a,b,c]])=>[i,den/c*a,den/c*b]);
 const choices=[];
 for(let x=-6;x<=6;x++)for(let y=-6;y<=6;y++){
  if(norm(x,y)!==D)continue;
  const pts=normalized.map(([i,a,b])=>[i,(a*x-b*y)/den,(a*y+b*x+b*y)/den]);
  if(pts.every(v=>Number.isInteger(v[1])&&Number.isInteger(v[2])))choices.push({x,y,pts});
 }
 assert(choices.length===6,'full-chart integrality');
 const {x,y,pts}=choices[0],st=stored.get(row.id);
 assert(st&&JSON.stringify(pts)===JSON.stringify(st.sites)&&String(st.baseline)===String([x,y]),'saved lattice chart');
 const key=canon(pts.map(p=>p.slice(1)));if(!types.has(key))types.set(key,{coordinates:JSON.parse(key),members:[]});types.get(key).members.push(row.id);
 const diameter=Math.max(...pts.flatMap(a=>pts.map(b=>norm(a[1]-b[1],a[2]-b[2]))));
 assert(diameter===st.diameter_squared,'diameter');diameters[diameter]=(diameters[diameter]||0)+1;denominators[den]=(denominators[den]||0)+1;siteCount+=pts.length;
}
const classes=[...types.values()].sort((a,b)=>a.members[0]-b.members[0]);classes.forEach((c,i)=>c.key=i);
const maximal=classes.filter(a=>!classes.some(b=>a!==b&&into(a.coordinates,b.coordinates))).map(c=>c.key);
assert(String(maximal)==='25,26,29,32,33,34','maximal patches');
const best=JSON.parse(read('triangle-universal-carriers.json'));
for(const mode of [false,true]){
 const min=mode?17:20;const witnesses=best.find(x=>x.three_rare_only===mode);const pieces=tri.filter(t=>!mode||t.rare===3);
 for(const t of pieces){const saved=witnesses.congruent_placements.find(x=>x.orbit===t.id);assert(all(t.points,witnesses.coordinates).some(z=>z.mask===saved.mask),'positive universal embedding')}
 for(const j of maximal){const B=classes[j].coordinates,lists=pieces.map(m=>all(m.points,B).map(z=>z.mask));if(lists.some(q=>!q.length))continue;const result=search(B.length,lists,mode?15:16);assert(result.best===min,'minimum within envelope')}
}
assert(count===42802&&coordinates===556426&&stored.size===394&&siteCount===7563&&classes.length===36,'shape census');
console.log(JSON.stringify({status:'PASS',quartets:count,indexed_sites:coordinates,distinct_chart_sites:siteCount,charts:stored.size,classes:classes.length,maximal,diameters,denominators,minimum_within_envelope:{all:20,extremal:17}}));
