import { pathToFileURL } from "node:url";
// Enumerate the exact 26-cell strip closure, then verify each indexed transition
// by a second cell-by-cell implementation of Rule 30.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

export function certificate() {
  const width = 26, limit = 2**width-1;
  const phases = Array.from({length: 4}, () => new Set());
  const seeds = Array.from({length: 16}, (_, i) => 32+i*2**22);
  const queue = seeds.map(x => [0,x]);
  for (const x of seeds) phases[0].add(x);
  const next = (x,p,e) =>
    (((x << 1) | (p % 2)) ^ (x | (x >> 1) | (e << 25))) & limit;
  for (let i=0; i<queue.length; i++) {
    const [p,x]=queue[i], following=(p+1)%4;
    for (const e of [0,1]) {
      const y=next(x,p,e);
      if (phases[following].has(y)) continue;
      phases[following].add(y);
      queue.push([following,y]);
    }
  }
  const states = seeds.map(x=>[0,x]);
  for (let p=0; p<4; p++) {
    for (const x of Array.from(phases[p]).sort((a,b)=>a-b)) {
      if (p!==0 || !seeds.includes(x)) states.push([p,x]);
    }
  }
  const index=new Map(states.map(([p,x],i)=>[x*4+p,i]));
  return states.map(([p,x])=>{
    const left=index.get(next(x,p,0)*4+(p+1)%4);
    const right=index.get(next(x,p,1)*4+(p+1)%4);
    if (left===undefined || right===undefined) throw Error("Missing successor");
    return BigInt(x)+(BigInt(p)<<26n)+(BigInt(left)<<28n)+(BigInt(right)<<41n);
  });
}

function independentlyCheck(entries) {
  const N=entries.length, mask26=(1n<<26n)-1n, mask13=(1n<<13n)-1n;
  const rec=entries.map(s=>{const z=BigInt(s);return {state:Number(z&mask26),phase:Number(z>>26n&3n),
    children:[Number(z>>28n&mask13),Number(z>>41n&mask13)]};});
  const states=new Set(rec.map(r=>r.state+'/'+r.phase));
  if(states.size!==N)throw Error('Duplicate state and phase');
  let local=0, outgoing=0, visible=0;const phases=[0,0,0,0];
  for(let i=0;i<16;i++){
    if(rec[i].phase!==0||rec[i].state!==32+i*2**22)throw Error('Missing initial completion');
  }
  for(let i=0;i<N;i++){
    const r=rec[i], p=r.phase, c=p%2;
    phases[p]++;
    if(c===0){visible++;if((r.state%2)!==Number(p===2))throw Error('Wrong white-phase bit');}
    for(let e=0;e<2;e++){
      const target=rec[r.children[e]];
      if(!target||target.phase!==(p+1)%4)throw Error('Invalid next phase or index');
      for(let k=0;k<26;k++){
        const bit=(x,j)=>Math.floor(x/2**j)%2;
        const left=k===0?c:bit(r.state,k-1);
        const middle=bit(r.state,k),right=k===25?e:bit(r.state,k+1);
        if(bit(target.state,k)!==(left^Number(middle||right)))throw Error('Invalid physical strip update');
        local++;
      }
      outgoing++;
    }
  }
  const positions=[-57,-50,-43,-36,-29,-22,-15,-8,-1,6,22];
  let cells=Array.from({length:131},(_,i)=>Number(positions.includes(i-65)));
  const history=[];
  for(let t=0;t<=64;t++){
    history.push(cells[65-t]);
    cells=cells.slice(1,-1).map((c,i)=>cells[i]^Number(c||cells[i+2]));
  }
  const first=history.findIndex((c,t)=>c!==t%2);
  if(first!==63)throw Error('Width21 witness did not depart at age63');
  for(let k=0;k<64;k++)if(positions.includes(-k)!==(k%7===1))throw Error('Wrong western witness');
  for(let j=1;j<=21;j++)if(positions.includes(j)!==(j===6))throw Error('Wrong right prefix');
  return {states:N,states_by_clock_phase:phases,directed_transitions:outgoing,
    distinct_26_cell_rule_checks:local,white_phase_checks:visible,initial_26_bit_completions:16,
    fixed_eastern_bits:22,finite_counterexample_ones:positions,physical_counterexample_trace:history.join(''),
    first_mismatch:63,western_observations_matching_ether:64};
}

function digest(entries) {
  const bytes=Buffer.alloc(7*entries.length);
  entries.forEach((v,i)=>{
    for(let j=0;j<7;j++) bytes[7*i+j]=Number((v>>BigInt(8*j))&255n);
  });
  return createHash("sha256").update(bytes).digest("hex");
}
function main() {
const entries=certificate();
const output=JSON.stringify({...independentlyCheck(entries),binary_sha256:digest(entries)},null,2)+"\n";
if (process.argv[2]) {
  const expected=readFileSync(process.argv[2],"utf8").replaceAll("\r\n","\n");
  if (output!==expected) throw Error("Recorded finite certificate does not match");
} else {
  process.stdout.write(output);
}
}
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main();
