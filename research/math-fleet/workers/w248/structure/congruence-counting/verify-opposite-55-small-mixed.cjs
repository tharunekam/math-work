'use strict';
const fs=require('node:fs'),path=require('node:path');
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function rowHeight(K){
 let H=1;function add(r,a,b){if(r<=K)H=Math.max(H,Math.abs(a),Math.abs(b));}
 function visit(a,b,r,s){if(r>=K)return;const x=b+s*a;add(r+1,a,x);add(r+2,x,-a);visit(a,x,r+1,s);if(r+2>K)return;const t=-a+s*x;add(r+2,t,-x);add(r+3,x,t);visit(t,-x,r+2,-s);}
 visit(0,1,0,1);visit(0,1,0,-1);return H;
}
function proof(source,dir,produce=false,replay=false){
 if(rowHeight(27)!==2847||rowHeight(28)!==3927)throw Error('universal row height');

 const read=k=>JSON.parse(fs.readFileSync(path.join(dir,k),'utf8')),immutable=k=>JSON.parse(fs.readFileSync(path.join(source,k),'utf8')),write=(k,a)=>fs.writeFileSync(path.join(dir,k),JSON.stringify(a)+'\n');
 const rf=require(path.join(source,'verify-odd-level-split-frames-7001.cjs')).verify().rows.filter(r=>r.n<=6774),index=read('odd-opposite-55-frame-pairs-index.json'),rows=index.shards.flatMap(read);
 if(index.limit!==55||index.stats.K!==28||index.stats.rowHeight!==3927||rows.length!==1775||rows.reduce((s,r)=>s+r.pairs.length,0)!==34100)throw Error('initial census');
 if(replay){const chk=require(path.join(dir,'exact-bounded-opposite-gap-candidates.cjs')).enumerate(rf,55);
  if(!eq(rows,chk.rows)||!eq(index.stats,chk.stats))throw Error('true original gap replay');}
 const known=new Set(immutable('all-signed-principal-systoles-through-58.json').classes.filter(r=>r.length<=58).map(r=>r.n));
 let total=rows.filter(r=>!known.has(r.n)).map(({n,pairs})=>({n,pairs:pairs.map(([a,b,l])=>[a,b,l,[a+1,a+2].filter(v=>v===b+1||v===b+2)])}));
 const counts=[];for(const L of [54,56,58]){
  const prefix='opposite-55-conditional-circle-'+L,qs=total.map(({n,pairs})=>({n,ks:[...new Set(pairs.flatMap(r=>r.slice(0,2)))].sort((a,b)=>a-b)}));let records=[];
  if(produce){const raw=read('bounded-mixed-1341-7001-at-'+L+'-index.json').shards.flatMap(read);const by=new Map(raw.map(r=>[r.n,new Map(r.rows.map(x=>[x[0],x]))]));
   records=qs.map(({n,ks})=>({n,rows:ks.map(k=>by.get(n).get(k))}));const shards=[];
   for(let i=0;i<records.length;i+=100){const f=prefix+'-'+i+'.json';shards.push(f);write(f,records.slice(i,i+100));}write(prefix+'-index.json',{L,shards});
  }else{const ix=read(prefix+'-index.json');if(ix.L!==L)throw Error('wrong cap');records=ix.shards.flatMap(read);}
  if(!eq(qs,records.map(r=>({n:r.n,ks:r.rows.map(t=>t[0])}))))throw Error('missing signed data');
  if(replay&&!eq(require(path.join(source,'opposite-terminal-population-sieve.cjs')).sieve(qs,L,192).details,records))throw Error('signed circle replay');
  const by=new Map();for(const {n,rows}of records){const jumps=new Map();for(const [k,tag,x]of rows){const ok=[];
   if(tag==='mixed'){if(!Number.isInteger(x)||x>k||x>L)throw Error('bad signed height');}
   else{if(!x.length)throw Error('no proposed diameter');for(const [D,reason,a,b,c]of x){
    if(D!==k+1&&D!==k+2)throw Error('split diameter');
    if(reason==='diameter'){if(b<=D||b>Math.min(a+2,L+1))throw Error('invalid diameter bound');}
    else{if(![a,b,c].every(Number.isInteger)||a<2||b<8||c<Math.max(a,b))throw Error('invalid population bound');
     if(reason==='undecided'&&a<=192&&b<192&&c<384)ok.push(D);
     else if(reason!=='population'||(a<=192&&b<192&&c<384))throw Error('unpaid population');
    }
   }}jumps.set(k,ok);
  }by.set(n,jumps);}
  const next=[];for(const {n,pairs}of total){const p=[];for(const [a,b,g,t]of pairs){const d=t.filter(v=>by.get(n).get(a).includes(v)&&by.get(n).get(b).includes(v));if(d.length)p.push([a,b,g,d]);}if(p.length)next.push({n,pairs:p});}
  total=next;counts.push([L,total.length,total.reduce((s,r)=>s+r.pairs.length,0)]);
 }
 if(!eq(counts,[[54,685,2830],[56,268,419],[58,3,3]]))throw Error('uncovered pair');
 const {frame,check}=require(path.join(source,'euclidean-translation-certificates.cjs'));
 const frames=[[4999,68,283,-260,70,65,1,-2],[5597,59,575,129,59,58,1,0],[6107,61,509,-367,61,61,-1,0]];
 for(const [n,b,z,x,e,h,s,t]of frames){const f=frame(n,z,x),u=(f.b%n+n)%n;if(e!==Math.min(u,n-u)||s!==(e===u?1:-1)||f.cost!==h||h>e||b!==Math.ceil((e+h)/2)||h+Math.abs(t)>b)throw Error('final frame');
  check(n,s*b,z,x,t,h+Math.abs(t));const q=total.find(r=>r.n===n);if(!q||q.pairs.some(p=>Math.max(p[0],p[1])<b))throw Error('unpaid final split');}
 let worst=Infinity;for(let L=56;L<=130;L++){const h=Math.max(0,1+Math.floor((73-L)/4));worst=Math.min(worst,4+2*Math.ceil(3*L/2)+4*h);}
 if(worst!==192)throw Error('endpoint-chain minimum');return {limit:55,midpointHeights:[2847,3927],maxModulus:6774,oddPhysicalLevels:rows.length,exponentPairs:34100,stages:counts,finalLevels:total,minOppositeChain:worst};
}
if(require.main===module){const dir=process.env.W248_PACKET_DIR||__dirname,src=process.env.W248_SOURCE_DIR||__dirname;console.log(JSON.stringify(proof(src,dir,process.argv.includes('--build'),process.argv.includes('--replay'))));}
module.exports={proof};
