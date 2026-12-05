import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {inflateSync,deflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
function screening(catalogue,maskRows,edgesRaw,oldNative,delta,inflate,encode){ const V=2187,small=Array.from({length:81},(_,x)=>Array.from({length:81},(_,y)=>{let a=x,b=y,z=0,p=1;while(a||b){z+=((a+b)%3)*p;p*=3;a=a/3|0;b=b/3|0;}return z;}));
 const plus=(x,y)=>small[x%81][y%81]+81*small[x/81|0][y/81|0],op=Array.from({length:V},(_,x)=>plus(x,x)),rep=x=>Math.min(x,op[x]),diff=(x,y)=>plus(x,op[y]),rest=(x,y)=>[rep(plus(x,y)),rep(diff(x,y))];
 const pg=Array.from({length:V},(_,v)=>v).filter(x=>x>0&&x===rep(x)),enc=r=>r.reduce((s,c)=>3*s+c,0);
 const bose=catalogue.rows.flatMap(v=>[0,1,2].map(i=>3*enc(v)+i)),sums=catalogue.rows.map((x,i)=>3*enc(x)+catalogue.phases[i]),occupied=new Set;
 for(const u of bose)for(const v of bose)if(u!==v)occupied.add(rep(diff(u,v)));
 const native=catalogue.specification.map(([i,j,k])=>{const a=sums[i],b=sums[j],c=3*enc(catalogue.rows[k])+(catalogue.phases[k]+1)%3,s=plus(a,plus(b,c)),h=rep(s);
 const arms=[rep(diff(a,b)),rep(diff(a,c)),rep(diff(b,c))],line=[...arms,h];for(const x of line)occupied.add(x);return {s,h,arms,line};});

 const bit=(a,k)=>(a[k>>3]&(1<<(k%8)))!==0,old=inflate(oldNative.retained_metadata.bitmask_zlib_base64),d=inflate(delta.bitmask_zlib_base64),before=new Uint8Array(old.length),after=new Uint8Array(old.length),dropped=[],surviving=[],metadata=[],fail=new Set(oldNative.newly_rejected.map(r=>r[0]+','+r[1])),rawCounts={},bins=[],mapOut=[];
 const edges=new Map,canonical=(d,t)=>Math.min(d,...rest(d,t))*V+t;
 for(const r of edgesRaw)if(r.end===null)for(const [a,t]of r.newFacts){const key=canonical(r.d,r.t),y=canonical(a,t);if(!edges.has(key))edges.set(key,new Set);edges.get(key).add(y);}
 let raw=0,newLive=0,previous=0,allShort=0,latestPositive=0,totalDirect=0,inferredOnly=0;
  for(const [i,base]of native.entries()){const seen=new Set(base.line),Gs=new Set(base.line),patterns=[],bits=inflate(maskRows[i].bitmaps.live_after_all);let rows=0,rawLocal=0;const local=new Uint8Array(bits.length),oldDorm=inflate(maskRows[i].bitmaps.live_dormant);
  for(const r of pg)if(!seen.has(r)){const outside=[r,...base.line.flatMap(u=>rest(u,r))];for(const v of outside)seen.add(v);if(outside.some(v=>occupied.has(v)))continue;
   const H=[...base.line,...outside];if(new Set(H).size!==13||outside.some(v=>Gs.has(v)))throw Error('Incorrect quotient fibre');
   for(const v of base.arms)for(const a of outside)patterns.push({v,a,H});}
  patterns.sort((x,y)=>x.v-y.v||x.a-y.a);if(patterns.length*4!==maskRows[i].domain)throw Error('Native catalogue mismatch '+i);
  for(let j=0;j<patterns.length;j++){const {v,a,H}=patterns[j],U=[base.h,...rest(base.h,a)],T=[a,...rest(a,v)],short=H.filter(x=>!base.line.includes(x)&&!U.includes(x)&&!T.includes(x));
   if(short.length!==4)throw Error('Wrong local cap size');
   for(let k=0;k<4;k++){const b=4*j+k,live0=!!(bits[b>>3]&(1<<(b%8))),x=k>>1?op[a]:a,y=k&1?op[v]:v;
    const values=new Map([...base.arms.map(r=>[r,base.s]),...U.map(r=>[r,x]),...T.map(r=>[r,y]),...short.map(r=>[r,0])]);if(values.size!==13)throw Error('Wrong signed table');

    raw++;rawLocal++;if(!live0||fail.has(i+','+(b+1)))continue;previous++;
    const facts=[...values.entries()],bad=facts.filter(([a,t])=>bit(d,a*V+t)),isDormant=bit(oldDorm,b);let consequences=[];
    if(!isDormant){const seen=new Set(facts.map(([a,t])=>canonical(a,t))),Q=[...seen];for(const f of Q)for(const z of edges.get(f)||[]){if(seen.has(z))continue;seen.add(z);Q.push(z);const a=Math.floor(z/V),s=z%V;for(const h of new Set([a,...rest(a,s)]))if(bit(d,h*V+s))consequences.push([h,s]);}}
    for(const [a,t]of facts){const p=a*V+t;before[p>>3]|=1<<(p%8);}
    if(bad.length||consequences.length){dropped.push({support:i,signed_id:b+1,direct:bad,inferred:consequences});if(bad.length)totalDirect++;else inferredOnly++;continue;}
    newLive++;rows++;if(!isDormant)latestPositive++;local[b>>3]|=1<<(b%8);for(const [a,t]of facts){const p=a*V+t;after[p>>3]|=1<<(p%8);}
  }}bins.push({support:i,canonical:rawLocal,retained:rows});mapOut.push({support:i,domain:patterns.length*4,survivor_bitmap:encode(local)});
 }
 if(raw!==167076||previous!==71971)throw Error('Unexpected original eligible count');const gone=[];let possible=0,shorts=0;
 for(let k=0;k<before.length;k++){if(before[k]!==old[k])throw Error('Wrong prior native upper envelope');const missing=before[k]&~after[k];for(let i=0;i<8;i++){const id=8*k+i;if(after[k]&(1<<i)){possible++;if(id%V===0)shorts++;}if(missing&(1<<i))gone.push([Math.floor(id/V),id%V]);}}
 return {report:{sample:323,signed_negative_cube:delta.combined_sha256,screened_cells:delta.combined_cells,canonical_native:raw,prior_native:previous,surviving_native:newLive,
 positive_triggered_survivors:latestPositive,dormant_survivors:newLive-latestPositive,new_native_deaths:previous-newLive,by_direct_assignments:totalDirect,by_inferred_assignments_only:inferredOnly,possible_cells:possible,possible_short_cells:shorts,newly_excluded:dropped,lost_native_possible_cells:gone,per_support:bins,ambient_solution:false},upper:after,masks:mapOut};
}
const [pos,out]=process.argv.slice(2);if(!out)throw Error('Usage: node native-623075.mjs POS OUTPUT');const read=p=>JSON.parse(readFileSync(p,'utf8')),dir=join(pos,'template-bank','joint-independent','global-cap');
const delta=read(join(pos,'short-domain','universal-conditional-all-rows-mask.json')),prev=read(join(dir,'native-71971-possible.json')),exclusive=read(join(dir,'native-exclusive-159.json'));const bytes=inflateSync(Buffer.from(delta.bitmask_zlib_base64,'base64'));const additional=inflateSync(Buffer.from(exclusive.bitmask_zlib_base64,'base64'));for(let i=0;i<bytes.length;i++)bytes[i]|=additional[i];for(const filename of ['post-conditional-short-1056.json','cross-plane-native-obstructions.json']){const rec=read(join(pos,'short-domain',filename)),piece=inflateSync(Buffer.from(rec.bitmask_zlib_base64,'base64'));for(let i=0;i<bytes.length;i++)bytes[i]|=piece[i];}delta.bitmask_zlib_base64=deflateSync(bytes).toString('base64');delta.combined_sha256='68b50bb1393c03eb4a175cde2aff3b7c996ed1daa347b4b83a8892ff280e2d68';delta.combined_cells=623075;
const result=screening(read(join(pos,'nonvector-plane-1','translated-line-search','input.json')).catalogue,read(join(dir,'native-472735-masks.json')).per_support,read(join(pos,'nonvector-plane-1','native-pair-census','native-intersections.json')).certificates,prev,delta,x=>inflateSync(Buffer.from(x,'base64')),x=>deflateSync(x,{level:9}).toString('base64'));
const hash=createHash('sha256').update(result.upper).digest('hex');if(hash!=='b61da3e2cc74be3f707b5c919c9559b02b4194f5f521171741585aeba47d46fa'||result.report.surviving_native!==71022)throw Error('Changed result');const record={...result.report,possible_sha256:hash,native_masks:result.masks.map(m=>({support:m.support,domain:m.domain,zlib_base64:m.survivor_bitmap})),encoding:'Survivor masks per support use canonical one-based signed IDs and bit index ID-1, LSB-first. Recover the possible OR from native-71971-possible.json by deleting every listed lost cell 2187*d+t.'};writeFileSync(out,JSON.stringify(record)+'\n');console.log(JSON.stringify([result.report.surviving_native,result.report.possible_cells,hash]));
