'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path');
const {reduce}=require('./reduce-rotated-split-35.cjs');
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const digest=s=>crypto.createHash('sha256').update(s).digest('hex');
const sourceNames=[
 'rotated-split-residuals-33.json',
 ...['40-48','49-50','51-52','53-54','55-56'].map(r=>'opposite-cusp-50-signed-bounds-'+r+'.json'),
 ...[1341,1501,1701,2001,2501,3201].map(n=>'opposite-52-population-at-52-'+n+'.json'),
 'opposite-52-population-at-54.json','opposite-52-population-at-56.json','opposite-52-exact-signed-circle-candidates.json'
];
function sources(dir){const build=new Map();
 for(const name of sourceNames){const f=path.join(dir,name);if(!fs.existsSync(f))continue;
  for(const z of JSON.parse(fs.readFileSync(f,'utf8')).details)for(const r of z.rows){
   const [k,t]=r;const ok=t==='mixed'&&r[2]<=k||t==='signed-diameter'&&r[4]>r[2]||
    t==='diameter'&&Array.isArray(r[2])&&r[2].length&&r[2].every(v=>v[1]==='diameter'&&v[3]>v[0]);
   if(ok&&!build.has(z.n+','+k))build.set(z.n+','+k,[name,r]);
  }
 }return build;
}
function residual(z,lookup){const out=[];for(const v of z.rows)for(const t of v.left){
 const hit=lookup.get(v.n+','+t[0])||lookup.get(v.n+','+t[1]);
 if(!hit)throw Error('uncertified true split '+JSON.stringify([v.n,t]));
 out.push([v.n,t,...hit]);
 }return out;
}
function collect(rawfile,ledgerDir,sourceDir){
 const bytes=fs.readFileSync(rawfile),r=JSON.parse(bytes),lookup=sources(sourceDir),chunks=[],obstructions=[],totals={physical:0,prior33:0,volume:0,frame:0,remaining:0},lens={};
 for(const [n,rs] of r.byLevel)for(const t of rs)lens[t[3]]=(lens[t[3]]||0)+1;
 for(let i=0;i<r.byLevel.length;i+=1000){const end=Math.min(r.byLevel.length,i+1000),z=ledgerDir?JSON.parse(fs.readFileSync(path.join(ledgerDir,'rot35-ledger-'+i+'.json'),'utf8')):reduce(r,i,end);
  if(z.start!==i||z.end!==end||z.rows.length!==end-i)throw Error('row coverage');
  for(let j=0;j<z.rows.length;j++){const a=z.rows[j],[n,rs]=r.byLevel[i+j];if(a.n!==n||a.physical!==rs.length||a.left.some(t=>!rs.some(v=>equal(v,t))))throw Error('arithmetic candidate');}
  const out=residual(z,lookup);obstructions.push(...out);
  for(const k of Object.keys(totals))totals[k]+=z.totals[k];
  chunks.push({start:i,end,totals:z.totals,ledgerSha256:digest(JSON.stringify(z)+'\n')});
 }
 const {byLevel,...stats}=r;return {stats,rawSha256:digest(bytes),levels:byLevel.length,taggedDistances:lens,chunks,totals,obstructions};
}
function verify(v){const lookup=sources(__dirname);let physical=0,remaining=0;for(const c of v.chunks){physical+=c.totals.physical;remaining+=c.totals.remaining;}
 for(const [n,t,name,row] of v.obstructions){const w=lookup.get(n+','+t[0])||lookup.get(n+','+t[1]);if(!equal(w,[name,row]))throw Error('changed geometric witness');}
 const count=Object.values(v.taggedDistances).reduce((a,b)=>a+b,0);
 if(v.stats.radius!==35||v.stats.minimumLevel!==1341||v.stats.minimumSplit!==37||v.stats.projectiveBall!==126491966||v.levels!==8124||count!==216114||physical!==count||remaining!==v.obstructions.length||v.obstructions.length!==v.totals.remaining||v.rawSha256!=='80d0b862e487ccb65474a96843265234de1dc06b46b637588c8fc0b5e9aa0149')throw Error('census totals');
 return {levels:v.levels,distances:count,remaining,totals:v.totals};
}
if(require.main===module){const v=require('./rotated-split-distance-35-certificate.json');if(process.argv[2]&&!equal(v,collect(process.argv[2],null,__dirname)))throw Error('radius-35 replay');console.log(JSON.stringify(verify(v)));}
module.exports={collect,verify,sources,residual};
