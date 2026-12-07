'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib');
function run(data,apa,mat,exact,checks){
 const n=28,P=data.naturalPermanent;
 const natural=apa.get('./natural-normalized-21-169.json').rows.find(x=>x.order===n);
 if(!natural||natural.permanent!==P||String(apa.get('./sparse-inner-minors').minor(28,[0]))!==P)throw Error('natural reference mismatch');
 const refs=new Map();for(const ref of data.references){const fresh=exact.enumerate(28,ref.inner,apa.get('./sparse-inner-minors').minor);
  if(JSON.stringify(fresh)!==JSON.stringify(ref)||refs.has(ref.inner.join(',')))throw Error('bad exact Gibbs reference');refs.set(ref.inner.join(','),fresh);}
 let count=0n,eq=0n,open=0n,leaves=0;const seen=[];
 for(const row of data.rows){const {p,r,ends=[]}=row,pre=p.fixedPrefix||[p.first];
  if(p.n!==28||p.analyticEnergy!=='reflection-scale-panel')throw Error('order or analytic energy');
  for(const q of seen){const k=Math.min(q.length,pre.length);if(q.slice(0,k).join()===pre.slice(0,k).join())throw Error('overlapping prefix sets');}seen.push(pre);
  let strict,identity,left,l;
  if(row.inner){const out=checks.check([row],apa,refs,P,mat);strict=out.strict;identity=out.identity;left=out.open;l=out.leaves;}
  else {const q=apa.check(p);if(JSON.stringify(q)!==JSON.stringify(r))throw Error('incorrect stock receipt');let closed=0;const pending=new Set(p.open.map(v=>v.join(',')));
   for(const w of ends){if(!pending.delete(w.prefix.join(','))||w.prefix.length!==27)throw Error('wrong endpoint');const f=Array(28).fill(0);w.prefix.forEach((d,i)=>{f[d]=i+1;});const bound=apa.get('./four-block-certificate').tangent(f,w.weights,w.groups,P);if(bound.status!=='bound'||bound.base[0]<=bound.base[1]||String(bound.base[0]*1000000000000n/bound.base[1]-1000000000000n)!==w.excessTrillionths)throw Error('bad direct lower bound');closed++;}
   strict=String(BigInt(q.strict)+BigInt(closed));identity=q.identity;left=String(BigInt(q.open)-BigInt(closed));l=q.leaves;}
  const fac=Array.from({length:27-pre.length},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n);
  if(BigInt(strict)+BigInt(identity)+BigInt(left)!==fac)throw Error('prefix total');count+=BigInt(strict);eq+=BigInt(identity);open+=BigInt(left);leaves+=l;
 }
 if(eq>1n)throw Error('duplicate natural');return {n,records:data.rows.length,leaves,strict:String(count),identity:String(eq),open:String(open),prefixes:seen};
}
module.exports={run};
if(require.main===module){const dir=__dirname,repo=process.argv[2],packet=process.argv[3];const cp=require('node:child_process'),crypto=require('node:crypto');
 if(!repo||!packet)throw Error('node verify.cjs PATH_TO_GIT_CHECKOUT parcel.json.gz');
 const ids=JSON.parse(fs.readFileSync(path.join(dir,'digests.json'),'utf8')),files={};
 for(const [name,sha] of Object.entries(ids)){const raw=cp.execFileSync('git',['-C',repo,'cat-file','blob',sha]);
 if(crypto.createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex')!==sha)throw Error('dependency digest');files[name]=raw.toString('utf8');}
 const api=require('./loader')(files),data=JSON.parse(zlib.gunzipSync(fs.readFileSync(packet))),result=run(data,api,require('./mix.cjs'),require('./exact-anchor.cjs'),require('./mixed-check.cjs'));
 if(JSON.stringify(result)!==JSON.stringify(data.receipt))throw Error('aggregate receipt');console.log(JSON.stringify(result));
}
