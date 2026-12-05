import {mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {signed33Inputs,verifyPrimaryNative} from '../verify-native-35.mjs';
import {searchRoot} from '../search-case.mjs';

const [inputs,pendingPath,outDir,reservePath,cutoffValue]=process.argv.slice(2);
if(!cutoffValue)throw Error('Usage: node screen-tail.mjs BARE_INPUTS PENDING_JSON OUTPUT RESERVATION UNIX_CUTOFF');
const cutoff=Number(cutoffValue),request=JSON.parse(readFileSync(reservePath)),pending=JSON.parse(readFileSync(pendingPath));
if(!Number.isInteger(cutoff)||!Array.isArray(pending))throw Error('invalid deadline or pending set');
const allowed=new Set(request.original_root_indices);
if(allowed.size!==64||new Set(pending).size!==pending.length||!pending.every(i=>allowed.has(i)))throw Error('invalid reserved range');
if(!pending.length)process.exit(0);
const k=request.primary_template;
const input=signed33Inputs(inputs,k);
verifyPrimaryNative(k,input);
const base=JSON.parse(readFileSync(join(input.here,'primary-'+k+'-native-35.json')));
const survivors=base.cases.flatMap((o,i)=>o.outcome==='retained'?[i]:[]);
if(JSON.stringify(survivors.slice(57,121))!==JSON.stringify(request.original_root_indices))throw Error('incomplete or changed reserved domain');
mkdirSync(outDir,{recursive:true});
for(const i of pending){
 if(Date.now()/1000>cutoff)break;
 const record=searchRoot(input,k,i,request.limits);
 const path=join(outDir,String(i)+'.json');
 writeFileSync(path,JSON.stringify(record)+'\n',{flag:'wx'});
 console.log(JSON.stringify({index:i,status:record.status}));
}
