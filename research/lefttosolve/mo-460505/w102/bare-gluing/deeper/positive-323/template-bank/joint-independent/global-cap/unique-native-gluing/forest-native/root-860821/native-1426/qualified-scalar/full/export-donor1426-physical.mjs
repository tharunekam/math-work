import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {readFileSync,writeFileSync} from 'node:fs';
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

writeFileSync(process.argv[2]+'/flags.bin',L.F);writeFileSync(process.argv[2]+'/classes.bin',new Uint8Array(L.K.buffer));writeFileSync(process.argv[2]+'/signs.dat',JSON.stringify([...L.R]));
