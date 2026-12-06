import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';

// Reconstruct only the original specimen. All ternary coordinates and signs are
// checked independently of the hull generator, nonvector plane and six-flat search.
export function verifyNativeRows(rows){
 const N=2187;
 const ternary=Array.from({length:N},(_,n)=>Array.from({length:7},(_,i)=>Math.floor(n/3**i)%3));
 function add(a,b){let r=0;for(let i=6;i>=0;i--)r=3*r+(ternary[a][i]+ternary[b][i])%3;return r;}
 const neg=Uint16Array.from({length:N},(_,i)=>add(i,i)),sub=(a,b)=>add(a,neg[b]),rep=x=>Math.min(x,neg[x]),axis=(a,b)=>rep(sub(a,b));
 const sites=['010000','000010','211222','001000','100000','011111','000000','000100','000001'];
 const phases=[2,2,0,2,0,1,0,0,1];
 const specs='018 238 458 678 027 147 367 587 034 154 274 684 046 136 286 576 053 123 463 783 065 185 245 375 071 261 351 481 082 172 342 562 160 250 380 470'.split(' ');
 const vertex=(i,increment)=>3*Number.parseInt(sites[i],3)+(phases[i]+increment)%3;
 const native=new Map([[1,0]]);
 for(const triple of specs){
   const a=vertex(triple[0],0),b=vertex(triple[1],0),c=vertex(triple[2],1),t=add(add(a,b),c);
   for(const [x,y] of [[a,b],[b,c],[c,a]]){
     const d=axis(x,y);
     if(native.has(d)&&native.get(d)!==t)throw Error('Inconsistent signed base');
     native.set(d,t);
   }
 }
 if(native.size!==109)throw Error('Wrong specimen');
 const keys=new Set(),singletons=new Set();
 let steps=0;
 for(const row of rows){
   const cells=row.cells??[row.canonical_code],key=cells.join(','),D=new Map(native);
   if(keys.has(key))throw Error('Duplicate clause');keys.add(key);
   for(const code of cells){
     const d=Math.floor(code/N),t=code%N,sides=new Set([d,rep(add(d,t)),rep(sub(d,t))]);
     if(!Number.isSafeInteger(code)||d<=0||d>=N||d!==rep(d)||d!==Math.min(...sides)||t===d||t===neg[d])throw Error('Invalid orbit');
     for(const v of sides){
       if(D.has(v)&&D.get(v)!==t)throw Error('Inconsistent clause');
       D.set(v,t);
       if(cells.length===1)singletons.add(v*N+t);
     }
   }
   const seen=new Set(row.seed);
   if(row.seed.length!==3||seen.size!==3)throw Error('Bad seed');
   let noncollinear=false;
   const [a,b,c]=row.seed;
   for(const [x,y,z] of [[a,b,c],[b,c,a],[c,a,b]]){
     const t=D.get(axis(x,y));if(t!==undefined&&sub(t,add(x,y))!==z)noncollinear=true;
   }
   if(!noncollinear)throw Error('Seed noncollinearity not explicitly certified');
   for(const [x,y,d,t,z] of row.steps??row.joins){
     if(!seen.has(x)||!seen.has(y)||x===y||seen.has(z)||axis(x,y)!==d||D.get(d)!==t||sub(t,add(x,y))!==z)throw Error('Invalid join in '+key);
     seen.add(z);steps++;
   }
   if(seen.size!==28)throw Error('Missing capacity contradiction');
 }
 return {native_directions:native.size,rows:keys.size,verified_joins:steps,unary_physical_cells:[...singletons].sort((a,b)=>a-b)};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [dir,mode='all']=process.argv.slice(2);
 if(!dir||!['all','unary'].includes(mode))throw Error('Expected AMBIENT_MINING_DIR [all|unary]');
 const read=n=>readFileSync(join(dir,n),'utf8'),sha=b=>createHash('sha256').update(b).digest('hex');
 const u=verifyNativeRows(JSON.parse(read('new-51-original-signed-obstructions.json')).witnesses);
 if(u.rows!==51||u.verified_joins!==1275||u.unary_physical_cells.length!==131)throw Error('Wrong unary counts');
 const priorPath='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json';
 const prior=JSON.parse(readFileSync(priorPath)),next=JSON.parse(read('absolute-signed-635614.json')),mask=inflateSync(Buffer.from(prior.bitmask_zlib_base64,'base64'));
 if(sha(mask)!==prior.bitmask_sha256)throw Error('Wrong baseline');
 for(const k of u.unary_physical_cells){if(mask[k>>3]>>(k&7)&1)throw Error('Repeated old cell');mask[k>>3]|=1<<(k&7);}
 if(sha(mask)!==next.bitmask_sha256||!mask.equals(inflateSync(Buffer.from(next.bitmask_zlib_base64,'base64'))))throw Error('Wrong combined mask');
 let total=0,steps=0;
 if(mode==='all'){
  const mf=JSON.parse(read('signed-closure-clause-manifest.json')),rows=[];
  for(const b of mf.blocks){const text=read(b.path);if(sha(text)!==b.sha256)throw Error('Wrong block hash');const r=JSON.parse(text);if(r.start!==rows.length||r.rows.length!==b.count)throw Error('Noncontiguous block');rows.push(...r.rows);}
  const v=verifyNativeRows(rows);total=v.rows;steps=v.verified_joins;
  if(total!==8453||steps!==211325)throw Error('Wrong multiorbit counts');
 }
 console.log(JSON.stringify({native_directions:109,unary_clauses:u.rows,new_signed_cells:131,unary_joins:u.verified_joins,absolute_sha256:sha(mask),additional_clauses:total,additional_joins:steps}));
}
