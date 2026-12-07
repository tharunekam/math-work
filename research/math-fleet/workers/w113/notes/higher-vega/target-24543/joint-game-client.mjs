import {spawn} from 'node:child_process';
import {readSync,writeSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
export function makeLP(){
const S=spawn('python3',['-u',fileURLToPath(new URL('physical-lp-service.py',import.meta.url))],{stdio:['pipe','pipe','inherit'],env:{...process.env,OMP_NUM_THREADS:'1',OPENBLAS_NUM_THREADS:'1'}});
S.stdin._handle.setBlocking(true);S.stdout._handle.setBlocking(true);
const inp=S.stdin._handle.fd,out=S.stdout._handle.fd,buffer=Buffer.alloc(65536);
function solve(A,b,c){
 const msg=Buffer.from(JSON.stringify([A,b,c])+'\n');
 for(let offset=0;offset<msg.length;)offset+=writeSync(inp,msg,offset,msg.length-offset);
 const pieces=[];let z;
 do{const n=readSync(out,buffer,0,buffer.length,null);if(!n)throw Error('HiGHS discovery server ended');z=Buffer.from(buffer.subarray(0,n));pieces.push(z);}while(z.at(-1)!==10);
 const r=JSON.parse(Buffer.concat(pieces));if(r.error)throw Error(r.error);return r;
}
return {solve,close(){S.stdin.end();S.kill();}};
}
