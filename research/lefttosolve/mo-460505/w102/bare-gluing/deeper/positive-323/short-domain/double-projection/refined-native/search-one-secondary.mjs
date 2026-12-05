import {readFileSync, writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {join} from 'node:path';
import {allTemplateTables} from '../../../nonvector-plane-1/native-pair-census/pencil-41/verify-through-vector-spaces.mjs';
import {geometry,selectedAxes,project} from './two-native-waves.mjs';
import {searchNativeChoices} from './search-native-choices.mjs';
import {verifyRow} from './verify-row.mjs';

const [data,geometryPath,prepared,indexString,destination]=process.argv.slice(2);
if(!destination)throw Error('Usage: node search-one-secondary.mjs SHORT_DOMAIN GEOMETRY45 PREPARED ROW OUTPUT_JSON');
const rowIndex=Number(indexString);
if(!Number.isInteger(rowIndex)||rowIndex<0||rowIndex>=529)throw Error('bad 529-catalogue row');
const sha=bytes=>createHash('sha256').update(bytes).digest('hex');
const read=name=>JSON.parse(readFileSync(join(data,name)));
const unzip=value=>inflateSync(Buffer.from(value,'base64'));
const catalogue=read('signed850-complete-double-pencil.json'),catalogueBytes=unzip(catalogue.rows_zlib_base64);
if(sha(catalogueBytes)!==catalogue.rows_sha256)throw Error('unverified row catalogue');
const sourceCatalogue=JSON.parse(catalogueBytes),row=sourceCatalogue[rowIndex],k=row.prior;
if(!catalogue.bounded_passes.some(v=>v[0]===rowIndex))throw Error('row had earlier physical exclusion');
const geometryInput=readFileSync(geometryPath);
if(sha(geometryInput)!=='027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323')throw Error('unexpected geometry');
const g=geometry(geometryInput),native=Int16Array.from(g.D);
const first=read('vector-1297-rare-models.json').find(a=>a.t===1834&&a.template===k).table;
const hostTables=[first,row.table],focus=selectedAxes(g,hostTables),extra=[[1322,0],[271,850],[1121,850],[1308,850]];
const baseRoot=readFileSync(join(prepared,'classes-'+k+'.bin')),baseFlags=readFileSync(join(prepared,'flags-'+k+'.bin'));
const start={1857:['04e4d157454b681a33b3f459e0d7e6a76da3b72e008f75b0f9b9257a86fc7075','3c7f88b31be9584e871336e36e1127bdea042e7dfa35ea1968d0ba1fa31cff30'],1861:['644c029b43900b3a9696866f2eb6fee0221c4fc3f1fc4deef1ec1bc083abef9f','12bf06ccbd2db814dd29575c1b8660ad047d79454fb694ecf09b554985cbf5d7']};
if(sha(baseRoot)!==start[k][0]||sha(baseFlags)!==start[k][1])throw Error('wrong initial physical partition');
if(new Uint8Array(Uint32Array.of(1).buffer)[0]!==1)throw Error('little-endian input required');
let state={K:new Uint32Array(baseRoot.buffer,baseRoot.byteOffset,g.N*g.F),flags:baseFlags};
const hashes=[];
for(let wave=1;wave<=2;wave++){
  state=project(g,{...state,hosts:hostTables,extra,only:new Set(focus)});
  if(state.failure){
    const outcome={status:'requires-positive-trace',row:rowIndex,case:row,wave,projection:state,verified_excluded:false};
    writeFileSync(destination,JSON.stringify(outcome)+'\n',{flag:'wx'});console.log(JSON.stringify(outcome));process.exit(0);
  }
  hashes.push(sha(state.flags));
}
const flags=state.flags;state=null;
const templateBank=Uint8Array.from(allTemplateTables().balanced.flat());
if(sha(templateBank)!=='e3b6ca70448aef7be26237a011914ba08834230fbc91d1d00d3765dc2b24cee4')throw Error('wrong balanced table order');
const full=read('signed1834-'+k+'-full-45-mask.json'),horn=read('signed1834-saturated-affine-horn.json').models.find(x=>x.template===k).mask;
const negativeMask=unzip(full.bitmask_zlib_base64),delta=unzip(horn.z);
if(sha(negativeMask)!==full.bitmask_sha256||sha(delta)!==horn.sha)throw Error('prior signed predicate checksum');
for(let i=0;i<negativeMask.length;i++)negativeMask[i]|=delta[i];
const result=searchNativeChoices(g,{native,flags,primary:first,secondary:row.table,negativeMask,templateBank});
const body={schema:'w102-residual-row-multiple-mandatory-hosts-v1',sample:323,conditional_on:[1297,1834],case:row,row:rowIndex,secondary_sum:row.t850,
  physical_sha256:hashes[1],negative_mask_sha256:sha(negativeMask),extra:[],physical_prerequisite:{kind:'two-restricted-native-waves',only:focus,firstHash:hashes[0],secondHash:hashes[1]}};
if(result.status==='excluded'){
  body.constraints=result.constraints;body.joint_trials=result.joint_trials;
  const verdict=verifyRow({cert:body,flags,first,native,templateBank,negativeMask,geometry:g,sourceCatalogue});
  console.log(JSON.stringify(verdict));
}else{
  body.status='bounded';body.examined=result.examined;console.log(JSON.stringify({row:rowIndex,status:'bounded',examined:result.examined}));
}
writeFileSync(destination,JSON.stringify(body)+'\n',{flag:'wx'});
