import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
function buildExplicit(source) {
 const cap=(a,b,offset=0)=>{const left=source.indexOf(a,offset),right=source.indexOf(b,left+1);if(left<0||right<left)throw Error('missing '+a);return source.slice(left,right)};
 const aliases=cap('open AnalyticOnNhd renaming','\nsection\nnamespace Ä');
 const zeros=cap('\nnamespace Æ\n','\nnamespace Ç\n');
 const ef=cap('def EF:Prop:=','set_option maxHeartbeats 4000000 in\nlemma aen');
 const perron=cap('\nsection\nnamespace Á\n','\nsection\nnamespace Ë\n');
 return `import Mathlib

/-!
# The truncated explicit formula for Chebyshev's psi function

Source: @carterleffen's canonical Erdős 687 explicit-formula proof, Git blob
1ed0f3d4a093f1457941130b286ca4496f2b0c12. These are the original analytic-order
and Perron-contour arguments, with their original declarations and notation.
The density and Vinogradov estimates for the complete prime-gap proof are separate.
-/

${aliases}
section
${zeros}
end

section
namespace È
open Complex Real Filter Finset
${ef}
end È
end
${perron}
`;
}
const [original, library, target] = process.argv.slice(2);
const source=readFileSync(original); const digest=x=>createHash('sha256').update(x).digest('hex');
if (createHash('sha1').update('blob '+source.length+String.fromCharCode(0)).update(source).digest('hex') !== '1ed0f3d4a093f1457941130b286ca4496f2b0c12') throw Error('original Git blob mismatch');
const explicit=buildExplicit(source.toString('utf8'));
if(digest(explicit)!=='4a307c57c37bb7696a4ec0da7b29b33db887be2c3ae6d5d086373fb80fd16dc8') throw Error('explicit-formula source mismatch');
const entry=readFileSync(library,'utf8');
const fragment=entry.slice(entry.indexOf('namespace Fleet687.'),entry.indexOf('#print axioms'))+'end Fleet687.ExplicitSplit\n';
const proof='import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2\nimport Mathlib\n\n-- Credit: @tharunekam\n'+explicit.slice('import Mathlib\n'.length)+'\n'+fragment+'\ntheorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2.H1 := Fleet687.ExplicitSplit.remainder\n';
if(digest(proof)!=='f26e81a4551b3437d0d2be0795a4102aea47351296870687779a86dfc42eee02') throw Error('clean proof hash mismatch');
writeFileSync(target,proof);
