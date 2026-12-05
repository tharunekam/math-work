function checkDeclarations(size) {
  const checks=Array.from({length:size},(_,i)=>
    'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'+
    'private theorem certChecked'+i+' : quotientOK certificateDB '+i+' = true := by decide +kernel');
  checks.push('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'+
    'private theorem certAllChecked (i : Fin '+size+') : quotientOK certificateDB i = true := by\n'+
    '  fin_cases i\n'+Array.from({length:size},(_,i)=>'  · exact certChecked'+i).join('\n'));
  return checks.join('\n\n')+'\n';
}

const fs = require("node:fs");
const p = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
fs.writeFileSync(process.argv[3], checkDeclarations(p.database.length));
