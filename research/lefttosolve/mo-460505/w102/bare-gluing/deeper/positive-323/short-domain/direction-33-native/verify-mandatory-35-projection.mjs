import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
const file=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
const digest=a=>createHash('sha256').update(a).digest('hex');
function nativeProjection(g,tables){const {N,add,sub,opp,rep}=g,dirs=Array.from({length:N-1},(_,i)=>i+1).filter(x=>rep[x]===x),line=(a,b)=>[a,b,rep[add(a,b)],rep[sub(a,b)]].sort((a,b)=>a-b),U=line(35,rep[112]),spaces=new Map();for(const u of U)for(const x of dirs)if(x!==u){const L=line(u,x);spaces.set(L.join('.'),L);}if(spaces.size!==1453)throw Error('wrong geometric pencil section');const possible=new Set();for(const H of tables)for(const [d,t] of H)if(t)possible.add(N*d+t);
 const mask=new Uint8Array(Math.ceil(N*N/8)),positive=[],count={spaces:spaces.size,long_orbits:0,absent:0,supported:0};for(const L of spaces.values())for(const h of L)for(const t of [h,opp[h]]){count.long_orbits++;const arms=L.filter(x=>x!==h),signs=arms.map(a=>possible.has(N*a+t));if(signs.some(Boolean)&&!signs.every(Boolean))throw Error('incomplete signed orbit');if(signs[0]){count.supported++;positive.push([arms[0],t]);}else{count.absent++;for(const d of arms){const i=d*N+t;mask[i>>3]|=1<<(i&7);}}}
 const cross=new Uint8Array(mask.length);let exhaustive=0;const us=new Set(U);for(const d of dirs)for(let t=1;t<N;t++){const s=rep[t];if(s===d)continue;const a=rep[add(d,t)],b=rep[sub(d,t)];if(d!==Math.min(d,a,b))continue;if(![d,s,a,b].some(x=>us.has(x)))continue;exhaustive++;if(!possible.has(N*d+t))for(const x of [d,a,b]){const i=x*N+t;cross[i>>3]|=1<<(i&7);}}
 if(exhaustive!==count.long_orbits||cross.some((v,i)=>v!==mask[i]))throw Error('independent marked signed census disagrees');positive.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);return {U,mask,positive,count};}

const N=2187;
const F=Array.from({length:N},(_,i)=>i);
const small=Array.from({length:81},(_,a)=>Array.from({length:81},(_,b)=>{
 let n=0;for(const p of [1,3,9,27])n+=p*((Math.floor(a/p)%3+Math.floor(b/p)%3)%3);return n;
}));
const add=(a,b)=>small[a%81][b%81]+81*small[Math.floor(a/81)][Math.floor(b/81)],opp=F.map(x=>add(x,x)),rep=F.map(x=>Math.min(x,opp[x])),sub=(a,b)=>add(a,opp[b]);
const g={N,add,sub,opp,rep}, expected=file('mandatory-35-signed-projection.json');
const raw=expected.models.map(({primary,possible_marked_orbits,forbidden_sha256})=>{
 const tables=file('primary-'+primary+'-native-35.json').cases.filter(r=>r.outcome==='retained').map(r=>r.cells);
 const p=nativeProjection(g,tables);
 if(digest(p.mask)!==forbidden_sha256||JSON.stringify(p.positive)!==JSON.stringify(possible_marked_orbits))throw Error('incorrect physical signed support');
 return p.mask;
});
const absolute=inflateSync(Buffer.from(file('../../global-vector-hosts/absolute-signed-635426.json').bitmask_zlib_base64,'base64'));
for(const d of [148,1266,1297]){const i=N*d+1834;absolute[i>>3]|=1<<(i&7);}
const prior=inflateSync(Buffer.from(file('../vector-1297-33-shared-pencil-mask.json').bitmask_zlib_base64,'base64'));
const all=Uint8Array.from(raw[0],(v,i)=>v&raw[1][i]),delta=Uint8Array.from(all,(v,i)=>v&~(absolute[i]|prior[i]));
const pop=a=>a.reduce((s,b)=>{for(;b;b&=b-1)s++;return s;},0);
if(digest(absolute)!==expected.absolute_sha256||digest(prior)!==expected.old_conditional_sha256||digest(all)!==expected.common_sha256||digest(delta)!==expected.delta_sha256||pop(delta)!==expected.new_conditional_cells_above_previous_shared_and_absolute)throw Error('signed mask mismatch');
console.log(JSON.stringify({mark:[35,112],signed_condition:[1297,33],common_cells:pop(all),fresh_cells:pop(delta),sha256:digest(delta)}));
