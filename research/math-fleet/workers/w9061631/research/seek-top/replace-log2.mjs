import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function minimalSeek(source,depth){const needle="private def collectPositions :";const old="let i := Nat.log2 bits";if(source.split(needle).length!==2 || source.split(old).length!==2)throw Error("Unrecognized index scanner");return source.replace(needle,"def seekTop (bits : Nat) : Nat → Nat → Nat\n  | 0, acc => acc\n  | steps+1, acc =>\n    let trial := acc + (1 <<< steps)\n    if bits >>> trial = 0 then seekTop bits steps acc else seekTop bits steps trial\n\n"+needle).replace(old,"let i := seekTop bits "+depth+" 0")}

const input=readFileSync(process.argv[2]);
const gitHash=b=>createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const known={'9c78093bf412e4fa2a8687225d213d55b94c8525':14,'ab60b74f00b710f829566103d05513e59655a4f2':17};
const base=gitHash(input),depth=known[base];
if(!depth)throw Error('Unrecognized original Lean source');
const output=Buffer.from(minimalSeek(input.toString('utf8'),depth),'utf8');
writeFileSync(process.argv[3],output);
console.log(JSON.stringify({base,depth,bytes:output.length,gitBlob:gitHash(output),sha256:createHash('sha256').update(output).digest('hex')}));
