import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {readFileSync,writeFileSync,renameSync,existsSync,mkdirSync} from 'node:fs';
const git=(rev,file)=>execFileSync('git',['show',rev+':'+file],{maxBuffer:32<<20,encoding:'utf8'});
const signedRoot=git('4a5076c8f8844a632429203f7260bfa6b6323d2b',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/project-native1426.mjs");
assert.equal(createHash('sha256').update(signedRoot).digest('hex'),'76b659bc97d8fabdff8dc0b2bf8b0a06813f718bf3b05ff834b12f0be4867b7c');
const marker='const [output,...args]=process.argv.slice(2);';
assert.equal(signedRoot.split(marker).length,2);
const reusable=signedRoot.slice(0,signedRoot.indexOf(marker))+'\nexport const ledger1426=root.ledger;';
const {ledger1426:L}=await import('data:text/javascript;base64,'+Buffer.from(reusable).toString('base64'));
const digest=a=>createHash('sha256').update(a).digest('hex');
assert.equal(digest(L.F),'061e0a9d293aec84b640dc43a7e60647198c8ab91e79ad135e1bde98f1feb45b');
assert.equal(digest(new Uint8Array(L.K.buffer)),'7c228a945a1cae565300a49f2d88ada045ec575f67d2f7db7718b8cf01273b8b');
const marks=m=>({f:L.F.subarray(2187*m,2187*(m+1)),k:L.K.subarray(2187*m,2187*(m+1))});
const readMask=(h,p)=>{const row=JSON.parse(git(h,p)),mask=inflateSync(Buffer.from(row.bitmask_zlib_base64,'base64'));assert.equal(mask.length,597872);assert.equal(digest(mask),row.bitmask_sha256);return mask;};
function fieldTables(){const N=2187,neg=new Uint16Array(N),a=new Uint16Array(N*N),df=new Uint16Array(N*N);for(let i=1;i<N;i++)neg[i]=(3-i%3)%3+3*neg[Math.floor(i/3)];for(let x=0;x<N;x++)for(let y=0;y<N;y++)a[x*N+y]=(x%3+y%3)%3+3*a[Math.floor(x/3)*N+Math.floor(y/3)];for(let x=0;x<N;x++)for(let y=0;y<N;y++){const t=a[x*N+neg[y]];df[x*N+y]=Math.min(t,neg[t]);}return {neg,a,df};}
function localSingle(mark,ff,kk,signs,side,right,joint,G){
 const N=2187,set=(m,k)=>!!(m[k>>>3]&(1<<(k&7))),{neg,a,df}=G,rep=d=>Math.min(d,neg[d]);
 const fixed=new Int16Array(N).fill(-1);for(let [d,t]of signs)fixed[d]=t;
 const positive=[],classes=new Map;for(let x=0;x<N;x++){if(ff[x]===1)positive.push(x);if(!classes.has(kk[x]))classes.set(kk[x],[]);classes.get(kk[x]).push(x);}
 const considered=new Set,proven=[],stamp=new Int32Array(N),known=fixed.slice();let generation=0,tests=0;
 for(let i=0;i<positive.length;i++)for(let j=0;j<i;j++){
 const x=positive[i],y=positive[j],d=df[x*N+y];if(fixed[d]>=0)continue;
 for(let z=0;z<N;z++){if(ff[z]!==0)continue;const t=a[a[x*N+y]*N+z],e=df[x*N+z],g=df[y*N+z],k=N*Math.min(d,e,g)+t;
 if(!set(right,k)||set(joint,k)||set(side,k)||considered.has(k))continue;
 const arms=[...new Set([d,e,g])];if(arms.length!==(t===0?1:3)||arms.some(h=>fixed[h]>=0)||(t&&fixed[rep(t)]===0))continue;considered.add(k);tests++;
 for(const h of arms)known[h]=t;
 generation++;const P=positive.slice(),trace=[],needed=new Set;let terminal;
 for(const q of P)stamp[q]=generation;
 function insert(z,from){if(stamp[z]===generation)return;trace.push(from);
  if(ff[z]===2){terminal=['exterior',z];return;}
  P.push(z);stamp[z]=generation;if(P.length===28){terminal=['capacity',P.slice()];return;}
  for(const w of classes.get(kk[z])){if(stamp[w]===generation)continue;trace.push(['transfer',z,w]);if(ff[w]===2){terminal=['exterior',w];return;}P.push(w);stamp[w]=generation;if(P.length===28){terminal=['capacity',P.slice()];return;}}
 }
 for(let w=1;w<P.length&&!terminal;w++)for(let u=0;u<w&&!terminal;u++){const x=P[u],y=P[w],e=df[x*N+y],s=known[e];if(s<0)continue;const z=a[s*N+neg[a[x*N+y]]];if(x===z||y===z||known[df[x*N+z]]!==s||known[df[y*N+z]]!==s)throw Error('invalid known orbit');insert(z,['join',x,y,z,e,s]);}
 for(const h of arms)known[h]=fixed[h];
 if(terminal){
  const required=new Set(terminal[0]==='exterior'?[terminal[1]]:terminal[1]),steps=[];
  for(let ii=trace.length-1;ii>=0;ii--){let q=trace[ii],o=q[0]==='join'?q[3]:q[2];if(!required.has(o))continue;required.delete(o);required.add(q[1]);if(q[0]==='join')required.add(q[2]);steps.push(q);}
  if([...required].some(v=>ff[v]!==1))throw Error('noninitial boundary');
  proven.push({key:k,mark,seeds:[...required].sort((x,y)=>x-y),steps:steps.reverse(),terminal});
 }
 }}
 return{mark,initial_member_count:positive.length,distinct_eligible_trials:tests,excluded:proven};
}
function verifySingles(result,marks,signs){
 const N=2187;function op(a,b,d){let out=0;for(let j=0,p=1;j<7;j++,p*=3){out+=p*((a%3+d*(b%3)+6)%3);a=Math.floor(a/3);b=Math.floor(b/3)}return out;}
 const axis=(a,b)=>Math.min(op(a,b,-1),op(b,a,-1));
 let joins=0,transfers=0,capacity=0,outside=0,largest=0;
 const all=new Map(signs);for(const row of result.excluded){const {f,k}=marks(row.mark),d=Math.floor(row.key/N),t=row.key%N;const added=[d,axis(d,op(0,t,-1)),axis(d,t)];if(Math.min(...added)!==d||new Set(added).size!==(t===0?1:3))throw Error('wrong canonical');let used=0;
 const positives=new Set(row.seeds);if(positives.size!==row.seeds.length||[...positives].some(x=>f[x]!==1))throw Error('initial member absent');
 for(const s of row.steps){const [tag,x,y,z,ar,total]=s;if(!positives.has(x))throw Error('missing first premise');
 if(tag==='transfer'){if(k[x]!==k[y])throw Error('wrong class');positives.add(y);transfers++;continue;}
 if(!positives.has(y)||new Set([x,y,z]).size!==3||axis(x,y)!==ar||op(op(x,y,1),z,1)!==total)throw Error('missing trace geometry');
 const ax=[ar,axis(x,z),axis(y,z)];if(!ax.every(q=>all.get(q)===total||(added.includes(q)&&t===total)))throw Error('unproved signed line');if(ax.every(q=>added.includes(q)&&t===total))used++;positives.add(z);joins++;
 }
 if(used===0)throw Error('proposed family unused');
 if(row.terminal[0]==='exterior'){const y=row.terminal[1];if(f[y]!==2||!positives.has(y))throw Error('missing exterior');outside++;}
 else {let p=row.terminal[1];if(p.length!==28||new Set(p).size!==28||p.some(x=>!positives.has(x)))throw Error('missing oversized hull');capacity++;}
 largest=Math.max(largest,row.steps.length);}
 return{proofs:result.excluded.length,joins,transfers,capacity,outside,largest};
}
const G=fieldTables(),signed=[...L.R],rhs=readMask('a522992e54b880cbaffc7fbf10cd10da59ab8d46',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-2971-support5/full-signed-d393-1553757.json");
const left=readMask('c06dc6798726dafb256945c918bc6e63c6bb36ef',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/qualified-scalar/donor1426-102-planes.json");
const joint=readMask('cddf6547ddeacfdb77cf538fa31f3abf4903cee3',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/qualified-scalar/d57-102-planes.json");
const omitted=new Set([33,578,2,46,373,87,1,20,100,361,250,1851,77,362,2077,2126,56,182,389,406,510,1421,1558,2296,3205,3,4,9,12,19,28,34,44,54,59,65,99,104,105,107,267,338,633,657,1435,1673,1683,1811,2044,2866,3327,5,6,7,8,10,11,13,14,15,16,17,18,21,22,23,24,25,26,27,29,30,31,32,35,36,37,38,39,40,41,42,43,45,47,48,49,50,51,52,53,55,57,58,60,61,62,63,64,66,67,68]);
function calculate(lo,hi,target){
if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo<0||lo>=hi||hi>3481||!target)throw Error('usage: node screen-remaining-planes.mjs first-mark exclusive-last output');
const scans=[],options=new Map;for(let m=lo;m<hi;m++){
 if(omitted.has(m))continue;
 const state=marks(m),r=localSingle(m,state.f,state.k,signed,left,rhs,joint,G);
 scans.push([m,r.initial_member_count,r.distinct_eligible_trials,r.excluded.length]);
 for(const row of r.excluded){const old=options.get(row.key);if(!old||row.steps.length<old.steps.length)options.set(row.key,row);}
}
const excluded=[...options.values()].sort((a,b)=>a.key-b.key);
const packet={scope:'Under native 7#1426, one further signed family whose other D57 carrier 7#1352 independently excludes that same family.',baseline:'cddf6547ddeacfdb77cf538fa31f3abf4903cee3',all_original_marks:3481,interval:[lo,hi],skipped_earlier_102:[...omitted].filter(m=>lo<=m&&m<hi),scans,excluded};
packet.replay=verifySingles(packet,marks,signed);
writeFileSync(target+'.tmp',JSON.stringify(packet)+'\n');renameSync(target+'.tmp',target);
console.log(JSON.stringify({interval:packet.interval,marks:scans.length,trials:scans.reduce((s,r)=>s+r[2],0),...packet.replay}));
}
const [mode,arg,dest]=process.argv.slice(2);
if(mode==='--all'){
 if(!arg||dest)throw Error('usage: node screen-remaining-planes.mjs --all output-directory');
 mkdirSync(arg,{recursive:true});
 for(let lo=0;lo<3481;lo+=160){
   const hi=Math.min(3481,lo+160),target=arg+'/'+String(lo).padStart(4,'0')+'-'+String(hi).padStart(4,'0')+'.json';
   if(existsSync(target)){
     const prev=JSON.parse(readFileSync(target,'utf8'));
     assert.equal(prev.baseline,'cddf6547ddeacfdb77cf538fa31f3abf4903cee3');assert.deepEqual(prev.interval,[lo,hi]);
     assert.deepEqual(prev.scans.map(r=>r[0]),Array.from({length:hi-lo},(_,i)=>lo+i).filter(m=>!omitted.has(m)));
     assert.deepEqual(verifySingles(prev,marks,signed),prev.replay);
     continue;
   }
   calculate(lo,hi,target);
 }
}else calculate(Number(mode),Number(arg),dest);
