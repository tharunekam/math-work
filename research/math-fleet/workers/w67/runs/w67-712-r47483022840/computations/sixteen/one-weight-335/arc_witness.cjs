'use strict';
const fs = require('node:fs'), assert = require('node:assert/strict');
const {family,rowBoundProof} = require(process.argv[2]);
const words = fs.readFileSync(process.argv[3],'utf8').trimEnd().split('\n');
const output = fs.createWriteStream(process.argv[4]);
let yesNodes=0,noNodes=0;
for (const [id,word] of words.entries()) {
  const t = family(16,word);
  const yes = rowBoundProof(t,85), no = rowBoundProof(t,86);
  assert.ok(yes.witness);
  assert.equal(no.witness,null);
  const rows=Array.from(yes.witness);
  let directions=0;
  for(let i=0;i<16;i++) {
    assert.equal((rows[i]>>i)&1,0);
    for(let j=0;j<16;j++) if((rows[i]>>j)&1) {
      directions++;
      assert.equal((rows[j]>>i)&1,0);
      for(let k=j+1;k<16;k++) if((rows[i]>>k)&1) assert.equal((t.links[i][j]>>k)&1,0);
    }
  }
  assert.equal(directions,85);
  output.write(JSON.stringify([id,rows,yes.calls,no.calls])+'\n');
  yesNodes+=yes.calls;noNodes+=no.calls;
}
output.end();
console.log(JSON.stringify({families:words.length,yesNodes,noNodes,maximum_arcs_on_each:85}));
