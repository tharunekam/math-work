import fs from 'node:fs';
import {createHash} from 'node:crypto';
function assembleParallel(base,core,bridge){
 const body=core.slice(core.indexOf('namespace W402.ParallelDegrees'),core.indexOf('#print axioms')).trim();
 const marker='/- Candidate-directed path pruning preserves every genuine unused neighbor. -/';
 if(base.split(marker).length!==2)throw Error('missing bounded graph adapter');
 let s=base.replace(marker,body+'\n\n'+bridge+'\n'+marker);
 const orig='def initialLabels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=\n  (List.range board.size).filter fun target =>\n    decide (2 ≤ target ∧ target ≠ pivot) && !adjacent board pivot target &&\n      !saturatedAt board.size (matrixRow board) minimal target';
 const next=`def initialLabels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  let word := W402.ParallelDegrees.counts board.bits board.size
  let high := ParallelRows.flagsMask board.size (ParallelRows.tag board word minimal)
  (List.range board.size).filter fun target =>
    decide (2 ≤ target ∧ target ≠ pivot) && !adjacent board pivot target &&
      !(ParallelRows.saturated board word high target)`;
 if(s.split(orig).length!==2)throw Error('initial label source mismatch');
 s=s.replace(orig,next).replace('simp [initialLabels, Bool.and_eq_true_iff, and_assoc]','simp [initialLabels, ParallelRows.saturated_correct, Bool.and_eq_true_iff, and_assoc]');
 const hi=s.indexOf('def highPair (board : Board)'),end=s.indexOf('def splitAt',hi);
 let fast=s.slice(hi,end).replace('  let high :=','  let word := W402.ParallelDegrees.counts board.bits board.size\n  let high :=').replace('def deficient (board : Board) : List Nat :=\n','def deficient (board : Board) : List Nat :=\n  let word := W402.ParallelDegrees.counts board.bits board.size\n').replaceAll('count (adjacent board vertex) board.size','ParallelRows.degreeAt board word vertex');
 s=s.slice(0,hi)+fast+s.slice(end);
 const cc='  change high.any (fun first => high.any fun second => adjacent board first second) = true at closed';
 if(s.split(cc).length!==2)throw Error('high-cover proof source mismatch');
 return s.replace(cc,'  unfold highPair at closed\n  simp only [ParallelRows.degreeAt_correct] at closed\n'+cc);
}
const read=p=>fs.readFileSync(new URL(p,import.meta.url),'utf8');
const core=read('ParallelDegrees.lean');
const adapter=read('ParallelRows.lean');
const bridge=adapter.slice(adapter.indexOf('namespace W402.GrowthProgram.ParallelRows'),adapter.indexOf('\n#print axioms')).trimEnd()+'\n';
const lean=assembleParallel(read('../antichain/candidate.lean'),core,bridge);
const sha=createHash('sha256').update(lean).digest('hex');
if(sha!=='2888c58c9351d19faaf2effaf25300b3e8e424b6595786ba1918401ef1dc6042')throw Error('unexpected assembled source');
if(process.argv[2])fs.writeFileSync(process.argv[2],lean);
console.log(JSON.stringify({bytes:Buffer.byteLength(lean),sha256:sha}));
