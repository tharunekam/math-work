import {readFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
const base=dirname(fileURLToPath(import.meta.url));
const read=name=>readFileSync(join(base,name),'utf8');
const assert=(condition,note)=>{if(!condition)throw Error(note);};
const models=[...read('TriangularWordCatalogue.lean').matchAll(/⟨(\d+),\d+,(\d+),\[[^\]]+\],\[((?:\([-0-9]+,[-0-9]+\),?)+)\]⟩/g)].map(m=>({id:+m[1],rare:+m[2],points:[...m[3].matchAll(/\((-?\d+),(-?\d+)\)/g)].map(z=>[+z[1],+z[2]])}));
const M=new Map(models.map(m=>[m.id,m.points]));
function independent(P,A,min){
 const g=(x,y)=>y===0n?(x<0n?-x:x):g(y,x%y);
 const pt=(x,y,d=1n)=>{const h=g(g(x,y),d);return [x/h,y/h,d/h].join('/');};
 const src=P.map(z=>z.map(BigInt)),anchor=A.map(z=>z.map(BigInt)),old=new Set(anchor.map(([x,y])=>pt(x,y))),hash=(a,b)=>a<b?-1:a>b?1:0;let ops=new Map(),answers=new Map(),best=0;
 for(const rev of [0,1]){const X=src.map(([x,y])=>rev?[x+y,-y]:[x,y]);
 for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){const [a,b]=X[i],u=X[j][0]-a,v=X[j][1]-b;const D=u*u+u*v+v*v;
 for(let t=0;t<anchor.length;t++)for(let l=0;l<anchor.length;l++)if(l!==t){const [x,y]=anchor[t],V=anchor[l][0]-x,W=anchor[l][1]-y,r=V*(u+v)+W*v,s=W*u-V*v,c=D*x-r*a+s*b,d=D*y-r*b-s*a-s*b;
 const h=[r,s,c,d,D].reduce(g);const op=[r,s,c,d,D].map(z=>z/h);const key=rev+':'+op.join('/');if(!ops.has(key))ops.set(key,[rev,op]);}}}
 for(const [rev,[r,s,c,d,D]] of ops.values()){const coords=src.map(([a0,b0])=>{const [a,b]=rev?[a0+b0,-b0]:[a0,b0];return pt(r*a-s*b+c,r*b+s*a+s*b+d,D);}).sort(hash);
 const overlap=coords.filter(s=>old.has(s)).length;best=Math.max(best,overlap);if(overlap>=min&&!answers.has(coords.join(';'))){const sn=r*r+r*s+s*s,sd=D*D,h=g(sn,sd);answers.set(coords.join(';'),{orientation:rev,coefficients:[r,s,c,d,D].map(String),squared_ratio:[String(sn/h),String(sd/h)],overlap,points:coords});}}
 return{transformations:ops.size,best,placements:[...answers.values()]};
}
function rotations(A){let a=[];for(let rev=0;rev<2;rev++){let q=rev?A.map(([x,y])=>[x+y,-y]):A.map(p=>p.slice());for(let k=0;k<6;k++){a.push(q);q=q.map(([x,y])=>[-y,x+y]);}}return a;}
function places(A,S,K,onlyCard=false){const required=S.length+A.length-K,R=rotations(A),target=new Set(S.map(([x,y])=>(x+64)*128+y+64)),U=new Map();let best=0;for(const Q of R){const d=new Map();for(const [x,y] of S)for(const [u,v] of Q){const key=(x-u+64)*128+y-v+64;d.set(key,(d.get(key)||0)+1);}for(const [key,h] of d){best=Math.max(best,h);if(onlyCard||h<required)continue;if(h===A.length)return [S];const tx=Math.floor(key/128)-64,ty=(key%128)-64;const pts=S.concat(Q.map(([u,v])=>[u+tx,v+ty]).filter(([x,y])=>!target.has((x+64)*128+y+64)));const hash=pts.map(([x,y])=>(x+64)*128+y+64).sort((a,b)=>a-b).join(',');if(!U.has(hash))U.set(hash,pts);}}return onlyCard?best:[...U.values()];}
function transform(points,[reflection,k,x,y]){
 let t=reflection?points.map(([u,v])=>[u+v,-v]):points;
 while(k--)t=t.map(([u,v])=>[-v,u+v]);
 return t.map(([u,v])=>[u+x,v+y]);
}
function subset(A,B){const S=new Set(B.map(x=>x+''));return A.every(x=>S.has(x+''));}
function share(a,b){const g=new Set(a.map(s=>s+''));return b.filter(s=>g.has(s+'')).length;}
function unitUnion(a,b){let n=a.length+b.length-6;if(n<=0)return true;let i=0,j=0;while(i<a.length&&j<b.length){if(a[i]<b[j])i++;else if(a[i]>b[j])j++;else {if(--n<=0)return true;i++;j++;}}return false;}
const positive=JSON.parse(read('triangle-universal-carriers.json'));
for(const row of positive)for(const w of row.congruent_placements){
 assert(subset(transform(M.get(w.orbit),w.code),row.coordinates),'positive small carrier');
}
const upper=JSON.parse(read('two-model-carriers-19.json'));
for(const [id,tr] of upper.other_321_placements)assert(subset(transform(M.get(id),tr),upper.other_321_carrier),'18-site subset');
for(const [id,w] of upper.placements)assert(share(M.get(184),transform(M.get(id),w))>=7,'pair with 184');
assert(upper.placements.length===321&&upper.other_321_placements.length===321,'pair inventory');
const core=M.get(184),old=core.map(([x,y])=>[x,y,1].join('/')),cache=new Map();
const get=id=>{if(!cache.has(id))cache.set(id,independent(M.get(id),core,7));return cache.get(id)};
const allFits=(a,b)=>get(a).placements.some(t=>get(b).placements.some(u=>new Set([...old,...t.points,...u.points]).size<=19));
assert(get(124).placements.length===12&&get(116).placements.length===60&&!allFits(124,116),'three-model lower bound');
assert(independent(M.get(215),M.get(0),10).best===9,'two-model lower bound');
const acc=new Set(core.map(x=>x+'')),rows=models.filter(x=>x.id!==184).map(m=>[m.id,places(m.points,core,19).map(S=>S.filter(q=>!acc.has(q+'')).map(([x,y])=>(x+64)*128+y+64).sort((a,b)=>a-b))]);
const exceptions=[];let tests=0;
for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++){
 tests++;let [a,P]=rows[i],[b,Q]=rows[j];
 if(!P.some(x=>Q.some(y=>unitUnion(x,y)))&&!allFits(a,b))exceptions.push([a,b]);
}
const rec=JSON.parse(read('small-carrier-obstructions.json'));
assert(tests===51360&&JSON.stringify(exceptions)===JSON.stringify(rec.three_shape_obstructions.map(t=>t.slice(1))),'all 70 triples');
const extremes=models.filter(m=>m.rare===3),two=[];
for(let i=0;i<extremes.length;i++)for(let j=0;j<i;j++){
 const a=extremes[i],b=extremes[j];
 if(places(a.points,b.points,16,true)<10&&independent(a.points,b.points,10).best<10)two.push([b.id,a.id]);
}
assert(JSON.stringify(two)===JSON.stringify(rec.two_extremal_obstructions),'all two-shape obstructions');
console.log(JSON.stringify({status:'PASS',sharp_number_all:20,sharp_number_extremal:17,three_shape_obstructions:exceptions.length,two_extremal_obstructions:two.length,irreducible_triple:[184,124,116],placements:[get(124).placements.length,get(116).placements.length]}));
