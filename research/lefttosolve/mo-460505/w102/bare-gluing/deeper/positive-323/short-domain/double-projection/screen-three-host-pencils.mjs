// Add a third compulsory vector plane to the previously verified pencil search.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
const [rowFile,censusFile,flagsFile,geometryFile,primaryFile,bankFile,output]=process.argv.slice(2);
const dir=join(dirname(fileURLToPath(import.meta.url)),'..'),json=p=>JSON.parse(readFileSync(p)),sha=b=>createHash('sha256').update(b).digest('hex');
async function extended(file,changes){
 let src=readFileSync(join(dir,file),'utf8');
 for(const [before,after]of changes){assert.equal(src.split(before).length,2);src=src.replace(before,after);}
 return import('data:text/javascript;base64,'+Buffer.from(src).toString('base64'));
}
const {testTwoHosts}=await extended('test-two-host-pencils.mjs',[['primary,secondary,extra','primary,secondary,extra,additionalHosts'],['[primary,secondary])','[primary,secondary,...additionalHosts])'],['h<2;h++','h<hosts.length;h++']]);
const {verifyTwoHostPencil}=await extended('verify-two-host-pencil.mjs',[['primary,secondary,extra,witness','primary,secondary,extra,witness,additionalHosts'],['[primary,secondary])','[primary,secondary,...additionalHosts])']]);
const row=json(rowFile),census=json(censusFile),flags=readFileSync(flagsFile),geom=readFileSync(geometryFile),bank=readFileSync(bankFile),N=2187;
assert.equal(sha(flags),row.physical_sha256);assert.equal(sha(geom),'027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323');assert.equal(sha(bank),'e3b6ca70448aef7be26237a011914ba08834230fbc91d1d00d3765dc2b24cee4');
const A=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);
for(let x=0;x<N;x++)for(let y=0;y<N;y++)A[N*x+y]=(x+y)%3+3*A[(x/3|0)*N+(y/3|0)];
const add=(x,y)=>A[N*x+y];for(let i=0;i<N;i++){opp[i]=add(i,i);rep[i]=Math.min(i,opp[i]);}
const sub=(x,y)=>add(x,opp[y]),dirs=Array.from({length:26},(_,i)=>i+1).filter(z=>rep[z]===z);
const native=Int16Array.from({length:N},(_,i)=>geom.readInt16LE(2*i)),primary=readFileSync(primaryFile,'utf8').trim().split('\n').map(l=>l.split(/\s+/).map(Number)),secondary=row.case.table,extra=[];
for(const [d,t]of row.required_lines)for(const a of new Set([d,rep[add(d,t)],rep[sub(d,t)]]))extra.push([a,t]);
const out=[];assert.deepEqual(census.two_host_case,row.case);
for(const h of census.survivors){
 const points=Array.from({length:27},(_,i)=>{let p=0;for(const d of h.basis){const v=i%3;i=i/3|0;if(v)p=add(p,v===1?d:opp[d]);}return p;});
 for(const k of h.templates){
  const cells=dirs.map((z,i)=>[rep[points[z]],points[bank[13*k+i]]]),arg={N,add,sub,opp,rep,native,flags,primary,secondary,extra,additionalHosts:[cells]};
  const witness=testTwoHosts(arg);if(witness.reason==='capacity')verifyTwoHostPencil({...arg,witness});out.push({basis:h.basis,template:k,cells,witness});
 }
}
writeFileSync(output,JSON.stringify(out)+'\n');console.log(JSON.stringify({original_row:row.row,third_host_cases:out.length,physical_capacity_exclusions:out.filter(r=>r.witness.reason==='capacity').length}));
