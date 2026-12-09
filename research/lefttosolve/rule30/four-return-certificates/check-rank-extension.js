'use strict';
const fs = require('node:fs');
const {phaseGeometry} = require('./phase-geometry.js');

function directStartup(last) {
  const agreements = [];
  for (let n=1;n<=last;n++) {
    const len=BigInt(n), mask=(1n<<len)-1n;
    let ring=1n, line=1n<<len;
    for(let t=0;t<n;t++) {
      const west=(ring<<1n & mask) | (ring>>(len-1n));
      const east=(ring>>1n) | ((ring&1n)<<(len-1n));
      ring=west^(ring|east);
      line=(line<<1n)^(line|(line>>1n));
    }
    if ((ring&1n)===((line>>len)&1n)) agreements.push(n);
  }
  return agreements;
}

function compare(forward,reverse,r) {
  const p=2**r;
  const a=forward.results.find(q=>q.rank===r), b=reverse.results.find(q=>q.rank===r);
  if(!a||!b||a.oddTests+1!==b.width||Math.floor(a.firstDifferent/2)!==a.oddTests)
    throw Error('the two record widths disagree');
  if(JSON.stringify(a.residues)!==JSON.stringify(b.residues))throw Error('the two phase lists disagree');
  const geom=phaseGeometry(r,a.residues);
  if(geom.triple_count!==a.threeTermProgressions.length)throw Error('three-term mismatch');
  const startup=Math.max(138,2*a.oddTests+2);
  const direct=directStartup(startup);
  if(JSON.stringify(direct)!=='[8]' || !a.residues.includes(4))throw Error('small circumference mismatch');
  // Every short genuine agreement also has white cells at all nine higher
  // published gate positions. Evaluate that exceptional half-size directly.
  const later=[[39,91],[40,93],[42,103],[46,111],[49,119],[53,127],[55,133],[56,135],[57,137]];
  const smallGateBits=later.map(([r,e])=>{
    let s=1n;
    for(let t=0;t<4+(e-1)/2;t++)s^=(s<<1n)|(s<<2n);
    return Number((s>>BigInt(e))&1n);
  });
  if(smallGateBits.some(Boolean))throw Error('small exception fails a published odd gate');
  const positiveNext=a.residues.find(x=>x>4);
  return {rank:r,number_of_physical_updates_in_each_replay:p,
    record_site:a.firstDifferent,odd_columns:a.oddTests,reverse_width:b.width,
    positive_circumferences_checked_directly:startup,small_agreements:direct,
    small_exception_later_gate_bits:smallGateBits,upper_natural_density_with_nine_published_records:
    [a.residues.length,2**(r+10)],only_eight_through:2*(positiveNext ?? p)-1,geometry:geom};
}
if(require.main===module) {
  const [forward,reverse,rank]=process.argv.slice(2);
  const read=name=>JSON.parse(fs.readFileSync(name,'utf8'));
  process.stdout.write(JSON.stringify(compare(read(forward),read(reverse),Number(rank)),null,2)+'\n');
}
module.exports={compare};
