import fs from 'node:fs';
import {createHash} from 'node:crypto';
function assemble(source, core) {
 const body=core.slice(core.indexOf('namespace W402.RowPopulation'),core.indexOf('#print axioms')).trim();
 const start=source.indexOf('namespace W402.EndpointCapacity\n\nopen SimpleGraph\nopen W402.EndpointMasks\n\ndef visibleDegree');
 if(start<0)throw Error('missing saturation namespace');
 const prior=source.slice(0,start),rest=source.slice(start);
 const old='def visibleDegree (n : Nat) (known : Nat → Nat) (v : Nat) : Nat :=\n  flagCount (fun u => (known v).testBit u) n';
 const next=`def visibleDegree (n : Nat) (known : Nat → Nat) (v : Nat) : Nat :=
  W402.RowPopulation.bounded (known v) n

theorem visibleDegree_eq (n : Nat) (known : Nat → Nat) (v : Nat) :
    visibleDegree n known v = flagCount (fun u => (known v).testBit u) n := by
  rw [visibleDegree, W402.RowPopulation.bounded_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [W402.RowPopulation.count, flagCount, Nat.zero_add, ih]`;
 let out=prior+body+'\n\n'+rest.replace(old,next);
 function replaceOne(before,after){
  if(out.split(before).length!==2)throw Error('expected exactly one location: '+before.slice(0,100));
  out=out.replace(before,after);
 }
 replaceOne('(u : Fin n) : visibleDegree n known u.val ≤ G.degree (names u) :=\n  flags_le_degree G names u _ (sound u)',
  '(u : Fin n) : visibleDegree n known u.val ≤ G.degree (names u) := by\n  rw [visibleDegree_eq]\n  exact flags_le_degree G names u _ (sound u)');
 replaceOne('  apply saturated_flags_cover G names v _ (sound v)\n  change G.degree (names v) ≤ visibleDegree n known v.val',
  '  apply saturated_flags_cover G names v _ (sound v)\n  rw [← visibleDegree_eq n known v.val]');
 replaceOne('    change flagCount (fun i => (matrixRow board j).testBit i) board.size = _',
  '    rw [visibleDegree_eq]');
 const hi=out.indexOf('def highPair (board : Board) : Bool :='),end=out.indexOf('def splitAt (board : Board)',hi);
 const signature=`def boardDegree (board : Board) (vertex : Nat) : Nat :=
  W402.EndpointCapacity.visibleDegree board.size (matrixRow board) vertex

theorem boardDegree_eq (board : Board) (vertex : Nat) :
    boardDegree board vertex = count (adjacent board vertex) board.size := by
  rw [boardDegree, W402.EndpointCapacity.visibleDegree_eq]
  have flags : (fun i => (matrixRow board vertex).testBit i) = adjacent board vertex := by
    funext i
    exact Nat.testBit_shiftRight _
  rw [flags]
  exact (W402.EndpointCapacity.flagCount_eq_card _ _).trans (count_named_flags _ _).symm

`;
 if(hi<0||end<0)throw Error('cannot find branch classifier');
 out=out.slice(0,hi)+signature+out.slice(hi,end).replaceAll('count (adjacent board vertex) board.size','boardDegree board vertex')+out.slice(end);
 replaceOne('  change high.any (fun first => high.any fun second => adjacent board first second) = true at closed',
  '  unfold highPair at closed\n  simp only [boardDegree_eq] at closed\n  change high.any (fun first => high.any fun second => adjacent board first second) = true at closed');
 return out;
}
const base=fs.readFileSync(new URL('../antichain/candidate.lean',import.meta.url),'utf8');
const core=fs.readFileSync(new URL('./RowPopulation.lean',import.meta.url),'utf8');
const lean=assemble(base,core);
if(createHash('sha256').update(lean).digest('hex')!=='abf3b79729728ef36dcf1c07202df2314cb12f2898c5759f3b790fec942c0dd5')throw Error('expected registered source SHA-256 differs');
if(process.argv[2])fs.writeFileSync(process.argv[2],lean);
console.log(Buffer.byteLength(lean));
