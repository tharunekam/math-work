// Render the independently computed Legendre child lookup records to Lean.
import {readFileSync} from "node:fs";
import {divisorCover, solutionTail} from "./divisor-cover.mjs";

function renderCells(rows, cells, smallTemplate, budget=4096){
 const byPrime=new Map(cells.map(v=>[v.x,v]));
 const ranks=new Map(rows.flatMap(w=>[[w.p,w.i*w.n],[w.q,w.j*w.n],[w.s,w.k*w.n]]));
 const start="private theorem at_small (rank p : ℕ) (h : p < 200000 ∧ 0 < rank ∧\n    primePrefix p = rank-1 ∧ primePrefix (p+1) = rank) : prime rank = p := by\n  obtain ⟨hb, hr, h0, h1⟩ := h\n  have c0 := (primePrefix_correct (n:=p) (by omega)).trans h0\n  have c1 := (primePrefix_correct (n:=p+1) (by omega)).trans h1\n  have hp : p.Prime := (Nat.count_succ_eq_succ_count_iff (p:=Nat.Prime) (n:=p)).mp (by omega)\n  exact prime_at_of_count hp c0\n\n";
 const tail=smallTemplate.slice(smallTemplate.indexOf('/-- The 86 positive indices'));
 const out=['import CellRank','','namespace A257926Finite.Legendre','','open OMA.S_oeis_a257926','',start.trim(),'',
   'set_option maxRecDepth 32768','set_option maxHeartbeats 0',''];
 let blocks=0;
 for(const [x,rank] of [...ranks].sort((a,b)=>a[0]-b[0])){
   if(x<200000){out.push('private theorem ranked_'+x+' : prime '+rank+' = '+x+' := at_small '+rank+' '+x+' (by decide +kernel)','');continue;}
   const row=byPrime.get(x);let packed=0n;const work=new Map();
   for(const {j,value,steps} of row.data){let fused=(steps-1)/2;if(!Number.isInteger(fused))throw Error('even trace');const cell=BigInt(value)+(BigInt(fused)<<29n);if(cell>=(1n<<39n))throw Error('cell width');packed|=cell<<BigInt(39*j);work.set(j,fused);}
   const dn='d'+x,ck='c'+x;
   out.push('private def '+dn+' (j : ℕ) : ℕ :=','  (0x'+packed.toString(16)+' >>> (39*j)) % 549755813888',
     'private def '+ck+' := Machine.checkedChild cellPi '+dn+' '+x,'');
   const ranges=[];let start=0,cost=0;
   for(let j=0;j<row.a;j++){const add=work.get(j)??1;if(j>start&&(cost+add>budget||j-start===512)){ranges.push([start,j]);start=j;cost=0;}cost+=add;}
   if(start<row.a)ranges.push([start,row.a]);
   const nodes=ranges.map(([l,r],i)=>{
     const name='h'+x+'_'+i;
     out.push('private theorem '+name+' : allOK '+ck+' '+(r-l)+' '+l+' = true := by decide +kernel');
     return {l,r,name};
   });
   blocks+=nodes.length;
   function join(xs){if(xs.length===1)return xs[0];const mid=xs.length>>1,l=join(xs.slice(0,mid)),r=join(xs.slice(mid));return{l:l.l,r:r.r,name:'(joinOK '+(l.r-l.l)+' '+(r.r-r.l)+' '+l.l+' '+l.name+' '+r.name+')'};}
   out.push('','private theorem ranked_'+x+' : prime '+rank+' = '+x+' :=','  rank_from_cells '+dn+' '+row.a+' '+x+' '+rank+
     ' (by decide +kernel) (by decide +kernel)','    '+join(nodes).name+' (by decide +kernel)','');
 }
 out.push(tail);return {source:out.join('\n'),blocks};
}
const read=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const originalRows=JSON.parse(read("../search/witnesses.json"));
const args=process.argv.slice(2);
if(args.length>1 || (args.length===1 && !["--fixed","--short","--cover"].includes(args[0])))
  throw Error("usage: node generate-cells.mjs [--fixed|--short|--cover]");
const cover=args[0]==="--cover";
const short=cover || args[0]==="--short";
const rows=cover ? divisorCover(originalRows) : originalRows;
const fixed=short || args[0]==="--fixed";
const dataPath=fixed?"../verification/fixed-child-counts.json":"../verification/fused-child-counts.json";
const cells=JSON.parse(read(dataPath)).map(r=>({...r,data:r.cells.map(([j,value,n])=>({j,value,steps:2*n+1}))}));
let proof=renderCells(rows,cells,cover?solutionTail(rows):read("Solution.lean")).source;
if(fixed)proof=proof.replace("import CellRank","import FixedRank")
  .replaceAll("Machine.checkedChild cellPi","Machine.checkedFixedChild fixedCellPi")
  .replaceAll("rank_from_cells","rank_from_fixed_cells");
if(fixed)
  proof=proof.replace(/(rank_from_fixed_cells d\d+ \d+ \d+ \d+ )\(by decide \+kernel\)/g, "$1(by norm_num1)");
if(short){
  proof=proof.replace("import FixedRank","import ShortRank")
    .replace("open OMA.S_oeis_a257926","open OMA.S_oeis_a257926 ShortPi")
    .replaceAll("fixedCellPi","inclusive")
    .replaceAll("rank_from_fixed_cells","rank_from_short_cells");
  const options="set_option maxRecDepth 32768\nset_option maxHeartbeats 0\n\n";
  proof=proof.replace(options,"").replace(/^private def d\d+ \(j : ℕ\) : ℕ :=/m, header=>options+header);
}
process.stdout.write(proof);
