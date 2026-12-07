import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {readFileSync} from 'node:fs';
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

const packet=JSON.parse(readFileSync(process.argv[2],'utf8'));
const rhs=readMask('a522992e54b880cbaffc7fbf10cd10da59ab8d46',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-2971-support5/full-signed-d393-1553757.json");
const keys=new Set;for(const row of packet.excluded){
 assert.ok(!keys.has(row.key));keys.add(row.key);
 assert.ok(rhs[row.key>>>3]&(1<<(row.key%8)));
}
const counts=verifySingles(packet,marks,[...L.R]);
assert.deepEqual(counts,packet.replay);
console.log(JSON.stringify(counts));
