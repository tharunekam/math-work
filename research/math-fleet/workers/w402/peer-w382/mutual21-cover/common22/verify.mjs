import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {physicalIncidence,verifyWithIncidence} from '../verify-excluded-core.mjs';
const load=name=>readFileSync(new URL(name,import.meta.url));
const raw=readFileSync(process.argv[2]), manifest=JSON.parse(load('./index.json'));
if(createHash('sha256').update(raw).digest('hex')!==manifest.physical_data_sha256)throw Error('physical data identity');
const incidence=physicalIncidence(raw.toString('utf8')), omissions=new Set();
let nodes=0,leaves=0,least=Infinity;
for(const part of manifest.parts) {
  const bytes=load(part.filename);
  const blob=createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
  if(blob!==part.file_git_blob || bytes.length!==part.file_bytes)throw Error('part identity');
  for(const proof of JSON.parse(bytes)) {
    const fixed=new Set(proof.fixed_columns_present), miss=manifest.columns.filter(c=>!fixed.has(c));
    if(proof.physical_data_sha256!==manifest.physical_data_sha256 || fixed.size!==22 ||
       miss.length!==2 || omissions.has(miss.join(',')) || proof.target_total!==35 ||
       proof.minimum_additional_columns!==13)throw Error('incomplete or duplicate omission');
    omissions.add(miss.join(','));
    const r=verifyWithIncidence(incidence,proof);
    nodes+=r.nodes;leaves+=r.leaves;least=Math.min(least,Number(r.least_integer_excess));
  }
}
if(omissions.size!==276 || nodes!==manifest.nodes || leaves!==manifest.leaves ||
    least!==manifest.minimum_excess || least<=0)throw Error('aggregate verification');
console.log(JSON.stringify({omissions:omissions.size,nodes,leaves,minimum_integer_excess:least,maximum_core_columns_in_size_34_cover:21}));
