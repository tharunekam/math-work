'use strict';
const candidate=require('./exact-small-gap-terminal-candidates.json').gapCandidates;
const torusPackets=['1434-1512','1653-1676','1713-1795','1797-1813','1822-1957','1974-2150'];
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(replay=false){
 if(candidate.cappedAt!==51||candidate.rows.length!==19)throw Error('wrong radius-50 candidate packet');
 const torus=new Map();
 for(const name of torusPackets)for(const row of require('./split-candidate-torus-'+name+'.json')){
  if(torus.has(row.n))throw Error('duplicate torus modulus');torus.set(row.n,row);
 }
 const excluded=[],levels=[],long=[];
 for(const q of candidate.rows){
  const s=q.gaps.filter(r=>r[2]<=50);
  if(!s.length){long.push(q.n);continue;}
  const x=torus.get(q.n);if(!x||x.cap!==q.D)throw Error('torus cap');
  const witness=x.rows.find(r=>r[1]===null||r[2]===null);
  if(witness){excluded.push({n:q.n,cap:q.D,unit:witness[0],coset:witness[1]===null?'diagonal':'antidiagonal'});continue;}
  const v=require('./complete-original-signed-spectrum-'+q.n+'.json'),n=q.n,D=v.signed.length-1;
  if(replay&&!equal(v,require('./primitive-phase-row-traversal.cjs').signedSpectrum(n)))throw Error('full traversal '+n);
  if(v.n!==n||v.signed.reduce((a,b)=>a+b,0)!==v.order||v.projective.reduce((a,b)=>a+b,0)*2!==v.order||v.signed[D]!==v.terminal.length)throw Error('sphere census '+n);
  if(D<q.D)throw Error('diameter lower bound');if(D>q.D){excluded.push({n,cap:q.D,diameter:D});continue;}
  const pd=v.translation_distances,rd=v.rotated_translation_distances,split=[],terminalSet=new Set(v.terminal.map(a=>a.join()));
  for(let e=0;e<n;e++){
   const plus=pd[e],minus=rd[e]+1,mat=[n-1,(n-e)%n,0,n-1];
   if(terminalSet.has(mat.join())!==(minus===D)||terminalSet.has([1,e,0,1].join())!==(plus===D))throw Error('signed terminal list');
   if(plus!==minus&&(plus===D||minus===D)){
    if(plus>=minus||!e)throw Error('split orientation');split.push(e);
   }
  }
  if(!equal(split,[...q.splits,...q.splits.map(k=>n-k)].sort((a,b)=>a-b)))throw Error('actual splits');
  const pairs=q.gaps.map(([i,j,cap])=>{const r=pd[(i+j)%n];if(Math.min(r,51)!==cap)throw Error('opposite distance');return [i,j,r];}).filter(v=>v[2]<=50);
  if(!equal(pairs,s))throw Error('pairs');
  const peak=Math.max(...v.signed),p=v.signed.indexOf(peak);
  for(let i=1;i<v.signed.length;i++)if(i<=p?v.signed[i]<=v.signed[i-1]:v.signed[i]>=v.signed[i-1])throw Error('strict unimodality '+n);
  levels.push({n,order:v.order,D,peakRadius:p,peak,preceding:v.signed.at(-2),terminal:v.signed.at(-1),splits:q.splits,pairs});
 }
 if(excluded.length+levels.length+long.length!==candidate.rows.length)throw Error('candidate partition');
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const ratio=levels.reduce((a,b)=>a.preceding*b.terminal<=b.preceding*a.terminal?a:b),g=gcd(ratio.preceding,ratio.terminal);
 const drop=Math.min(...levels.map(r=>r.preceding-r.terminal)),at=levels.filter(r=>r.preceding-r.terminal===drop).map(r=>r.n);
 return {radius:50,minimumLevel:1341,long,excluded,levels,minimumRatio:[ratio.preceding/g,ratio.terminal/g],minimumRatioLevels:levels.filter(r=>r.preceding*ratio.terminal===r.terminal*ratio.preceding).map(r=>r.n),minimumDrop:drop,minimumDropLevels:at};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));
module.exports={verify};
