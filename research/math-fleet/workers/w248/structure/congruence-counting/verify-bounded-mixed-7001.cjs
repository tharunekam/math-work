'use strict';
const fs=require('node:fs'),path=require('node:path'),os=require('node:os'),cp=require('node:child_process');
const {readCirclePacket}=require('./read-mixed-circle-census.cjs');
const {circleGuarantee,monotoneFrame}=require('./mixed-terminal-circle-guarantees.cjs');
function proof(source,dir,labels,checkBinary=null){
 const read=(base,f)=>JSON.parse(fs.readFileSync(path.join(base,f),'utf8'));
 const {rows,possibleExponents}=require(path.join(source,'verify-odd-level-split-frames-7001.cjs')).verify();
 const principal=read(source,'all-signed-principal-systoles-through-58.json').classes;
 const short=new Map(principal.filter(r=>r.length<=58).map(r=>[r.n,r.length]));
 const fourteen=new Set([1713,1797,1805,1813,2005,2297,2351,2551,2623,2811,2913,3117,3137,3189]);
 const {frame,check}=require(path.join(source,'euclidean-translation-certificates.cjs'));
 const frames=read(dir,'bounded-mixed-7001-extended-frames.json'),cuts=new Map();
 for(const [n,b,z,x,e,h,s,t]of frames){
  const f=frame(n,z,x),r=(f.b%n+n)%n;
  if(cuts.has(n)||e!==Math.min(r,n-r)||s!==(r===e?1:-1)||h!==f.cost||h>e||b!==Math.ceil((e+h)/2)||h+Math.abs(t)>b)throw Error('Euclidean witness '+n);
  check(n,s*b,z,x,t,h+Math.abs(t));cuts.set(n,b);
 }
 const applicable=new Map(),censuses=[];
 for(const label of labels){
  const {levels,meta}=readCirclePacket(label,dir),L=2*meta.K,ns=[...levels.keys()];
  censuses.push({label,cutoff:L,moduli:ns.length,first:ns[0],last:ns.at(-1),halfBall:meta.halfBall,rows:meta.rows,coordinateBound:meta.height,congruentRows:meta.matches,topPairs:meta.comparisons});
  if(checkBinary){
   const scratch=fs.mkdtempSync(path.join(os.tmpdir(),'signed-circles-'));
   try{const input=path.join(scratch,'levels'),output=path.join(scratch,'result.json');fs.writeFileSync(input,ns.join('\n')+'\n');
    cp.execFileSync(checkBinary,[String(meta.K),input,output],{stdio:['ignore','ignore','inherit']});const raw=fs.readFileSync(output,'utf8'),pivot=raw.indexOf(',"circles":[');if(pivot<0)throw Error('native result schema');
    const audit=JSON.parse(raw.slice(0,pivot)+'}');
    for(const key of ['K','halfBall','rows','height','matches','comparisons'])if(audit[key]!==meta[key])throw Error('differential census '+label+' '+key);
    let count=0,end=pivot+',"circles":['.length;const match=/\[(\d+),\[([-0-9,]+)\]\]/gy;
    while(count<ns.length){match.lastIndex=end;const row=match.exec(raw);if(!row||+row[1]!==ns[count])throw Error('differential modulus order');
     const n=ns[count++],v=row[2].split(',').map(Number),old=levels.get(n);if(old.length!==v.length||old.some((h,i)=>h!==v[i]))throw Error('physical replay '+n);
     end=match.lastIndex;if(count<ns.length&&raw[end++]!==',')throw Error('native row separator');}
    if(raw.slice(end).trim()!==']}')throw Error('native result footer');
   }finally{fs.rmSync(scratch,{recursive:true,force:true});}
  }
  for(const [n,v]of levels){
   const old=applicable.get(n);
   if(old&&old.L>L)throw Error('circles out of cutoff order');
   if(old&&old.r.some((h,e)=>h>=0?h!==v[e]:v[e]>=0&&v[e]<=old.L))throw Error('cross-radius signed word inconsistency at '+n);
   applicable.set(n,{L,r:v});cuts.set(n,Math.min(cuts.get(n)??Infinity,monotoneFrame(v)));
  }
 }
 let least=Infinity,remaining=0,directShort=0,allImpossible=0,activePowers=0;const low=[];
 for(const {n,ks}of rows){
  if(!applicable.has(n))throw Error('unobserved modulus '+n);
  if(short.has(n)&&(short.get(n)!==56||!fourteen.has(n)||n===1713)){directShort++;continue;}
  const {L,r}=applicable.get(n);let level=Infinity,best=null;
  for(const k of ks){if(k>=cuts.get(n))continue;const v=circleGuarantee(n,k,r,L);
   if(v.bound===Infinity)continue;
   const guarantee=short.get(n)===56?Math.max(1034,v.bound):v.bound;
   activePowers++;
   if(guarantee<level){level=guarantee;best={k,cap:L,options:v.options};}
  }
  if(!Number.isFinite(level)){allImpossible++;continue;}
  remaining++;least=Math.min(least,level);low.push({n,level,...best});
 }
 low.sort((a,b)=>a.level-b.level||a.n-b.n);
 if(rows.length!==2831||possibleExponents!==57525||applicable.size!==2831||least<192)throw Error('range or bound');
 return {originalModuli:rows.length,initialExponents:possibleExponents,censuses,extendedFrames:frames.length,settledByPrincipalClass:directShort,excludedByCircles:allImpossible,finiteBoundModuli:remaining,finiteBoundPowers:activePowers,guaranteedThrough:least,lowest:low.slice(0,20)};
}
module.exports={proof};
if(require.main===module){const dir=process.env.W248_PACKET_DIR||__dirname,src=process.env.W248_SOURCE_DIR||__dirname;
 const spec=JSON.parse(fs.readFileSync(path.join(dir,'bounded-mixed-7001-result.json')));
 const z=proof(src,dir,spec.censuses.map(r=>r.label),process.argv[2]||null);
 if(JSON.stringify(z)!==JSON.stringify(spec))throw Error('reported finite comparison did not reproduce');
 console.log(JSON.stringify(z));}
