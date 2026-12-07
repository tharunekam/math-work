"use strict";
// Normal CLI: node run-cold.js [58|59|60]. With no selected order all three proofs run.
const fs=require('node:fs'),path=require('node:path');
const base=process.env.W853_ASYMPTOTIC_BASE||path.dirname(__dirname),bundle=__dirname,api=require('./corrected-lattice');
const source=fs.readFileSync(path.join(bundle,'original-entry.js'),'utf8');
const mark='const opts=process.argv.slice(2);';
if(source.split(mark).length!==2)throw Error('unexpected canonical normal entry');
function install(dir){
 const tpl=path.join(dir,'cutoff-61-medium.js');fs.writeFileSync(tpl,api.repairTemplate(fs.readFileSync(tpl,'utf8')));
 for(const file of ['corrected-lattice.js','signed-quintic.js','joint-exp-shift.js','expected-groups.json'])fs.copyFileSync(path.join(bundle,file),path.join(dir,file));
 fs.copyFileSync(path.join(bundle,'cold-direct.js'),path.join(dir,'direct-lattice-certificate.js'));
}
new Function('require','__dirname','process','install',source.replace(mark,'install(dir);'+mark))(require,base,process,install);
