'use strict';
const fs = require('fs');
const core = require('./digit-flatness.js');
const lift = require('./digit-mod-four-lift.js');
const check=(ok,msg)=>{if(!ok)throw Error(msg);};
function product(table,N) {
  let a=Array(N+1).fill(0n);a[0]=1n;
  for(const [k,row] of table.entries()){
    const b=Array(N+1).fill(0n);
    for(let z=0;z<=N;++z) for(let j=0;z+(k+1)*j<=N;++j)
      b[z+(k+1)*j]+=a[z]*BigInt(row[j]);
    a=b;
  }
  return a;
}
function eqMachine(machine, alternator) {
  const seen=new Set(), pending=[[machine.start,alternator.start]];
  for(let i=0;i<pending.length;++i){
    const [p,q]=pending[i], key=p+','+q;
    if(seen.has(key))continue;seen.add(key);
    if(machine.terminal[p]!==alternator.value[q])return false;
    for(let d=0;d<2;++d)pending.push([machine.digits[p][d][0],alternator.next[q][d]]);
  }
  return true;
}
const plus={start:0,terminal:[1],digits:[[[0,1],[0,1]]]};
const alt={start:0,terminal:[1,1],digits:[[[1,1],[1,-1]],[[1,1],[1,1]]]};
const signs=[true,true,false,true].map((alternates,k)=>
  Array.from({length:1+Math.floor(23/(k+1))},(_,n)=>alternates&&n%2?-1:1));
const target=lift.periodicTarget(2,product(signs,23).map(Number));
const four=lift.compile(2,[alt,plus,alt],target);
check(eqMachine(four.row,lift.periodicTarget(2,[1,-1])),'derived first row');
const rows=[four.row,alt,plus,alt], cert=core.decide(2,rows);
check(cert.flat && core.verify(2,rows,cert),'full four-factor certificate');
// The W845 archive omits the constant +1 from every signing word.
const seed=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const N=seed.unshifted_through;
const table=seed.rows.map((s,k)=>{
  check(s.length===Math.floor(N/(k+1))&&/^[+-]*$/.test(s),'seed row');
  return [1,...Array.from(s,c=>c==='+'?1:-1)];
});
check(table.length===9&&N===135,'expected record seed');
const C=product(table,N), sigma=product([Array(N+1).fill(1),...table.slice(1)],N);
check(C.every(v=>v>=-1n&&v<=1n),'seed flat');
const rec=lift.firstFromPrefix(9,sigma,C);
check(rec.every((x,i)=>x===table[0][i]),'first-row prefix recovery');
const modified=C.map((v,n)=>n%3===0&&n>0?-v:v);
const newRow=lift.firstFromPrefix(9,sigma,modified);
const got=product([newRow,...table.slice(1)],N);
check(got.every((v,i)=>(v-modified[i])%4n===0n),'changed target residue');
let incompatible=false;
try {const bad=C.slice();bad[1]++;lift.firstFromPrefix(9,sigma,bad);} catch {incompatible=true;}
check(incompatible,'bad parity accepted');
console.log(JSON.stringify({four:{target_period:24,target_states:target.value.length,
  lift:four.counts,first:four.row.terminal.length,first_is_alternating_all_degrees:true,
  flat_certificate:cert},nine:{input_git_blob:'3e9fd0ff2e81227d446a0685364e9add423ff245',
  recovered_first_row_through:N,changed_flat_target_residues_checked:N+1,
  bad_parity_rejected:incompatible,taps:lift.taps(9)}},null,2));
