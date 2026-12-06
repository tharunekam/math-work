import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { execFileSync } from 'node:child_process';
const here=path.dirname(fileURLToPath(import.meta.url));
const records=JSON.parse(fs.readFileSync(path.join(here,'minimum-repairs.json'),'utf8'));
const temporary=fs.mkdtempSync(path.join(os.tmpdir(),'w247-minimum-repairs-'));
const result=[];
try {
  for(const record of records) {
    const i=record.sourceDesign;
    const base=JSON.parse(fs.readFileSync(path.join(here,'..','design-'+i+'.json'),'utf8'));
    const variants=[];
    for(const v of record.variants) {
      const rows=base.direction_blocks.filter((r,j)=>!v.remove_displayed_row_indices.includes(j)).concat(v.insert_rows);
      const input=path.join(temporary,'witness.json');
      fs.writeFileSync(input,JSON.stringify({section:base.section,direction_blocks:rows}));
      const stdout=execFileSync(process.execPath,[path.join(here,'..','physical','materialize.mjs'),input],{encoding:'utf8'});
      variants.push(JSON.parse(stdout));
    }
    result.push(variants);
  }
  process.stdout.write(JSON.stringify(result,null,2)+'\n');
} finally {
  fs.rmSync(temporary,{recursive:true,force:true});
}
