import fs from 'node:fs';
import crypto from 'node:crypto';
import vm from 'node:vm';
const [checker, geometry, restrictions, signedTable, original]=process.argv.slice(2);
const equal=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error('original physical partition disagreement')};
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
const source=fs.readFileSync(checker,'utf8');
const text=source.slice(0,source.indexOf('function directReplay'));
const build=vm.runInNewContext(text+'\nbuild');
const read=(p,h)=>{const d=fs.readFileSync(p);equal(sha(d),h);return d.toString('ascii')};
const spec=JSON.parse(fs.readFileSync(original,'utf8'));
const model=build(read(geometry,'fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7'),
  read(restrictions,'c1e8e7866f1ca67dbf7b755ce9609f2225f5352e35f40ffe615776783694190d'),
  read(signedTable,'42093e4e206792c1c2b0797fc6a3e2db2e224f7578a93ace2763a5edd15efe36'));
const root=model.initial();equal(root.ids,[9068]);equal(model.describe(9068),spec.fixed_physical_mark);
model.select(root,1572);equal(model.describe(1572),spec.group15_mark);
const licensed=model.groups[13].filter(i=>model.fit(root,i));
equal(licensed.length,83);equal(licensed.map(i=>model.describe(i)),spec.all_eligible_group45_marks);
const coordinateKey=c=>JSON.stringify([...c.ordinary_axes,...c.short_axes].sort((a,b)=>a-b));
equal(new Set(licensed.map(i=>coordinateKey(model.describe(i)))).size,16);
const out={signed_D112:1637,first_native_mark:9068,additional_signed_D889:261,second_native_mark:1572,
  compulsory_group_dense_index:13,shared_compulsory_native_line:[45,263,281,299],complete_eligible_row_ids:licensed,
  distinct_geometries:16,checker_sha256:sha(Buffer.from(source)),input_commits: [spec.parent_geometry_commit,spec.parent_signed_companions_commit]};
console.log(JSON.stringify(out,null,2));
