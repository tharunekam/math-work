import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {readSixFlatContext} from './project-all-marked-sixflat-signed-axes.mjs';
import {signedSixFlatNode,runSixTree} from './solve-marked-sixflat-signed-planes.mjs';
export function applySixMask(ctx,codes){const {A}=ctx.graph,N=2187;for(const code of codes){const d=Math.floor(code/N),t=code%N;for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]]){if(ctx.original.get(e)===t)throw Error('Native contradiction '+e+','+t);const k=e*N+t;ctx.absolute[k>>3]|=1<<(k&7);}}return ctx;}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [dir,prior,budget,out]=process.argv.slice(2),cap=Number(budget);if(!out||!Number.isSafeInteger(cap)||cap<1)throw Error('Expected STUDY_DIR PRIOR POSITIVE_BUDGET OUT');
 const r=n=>JSON.parse(readFileSync(join(dir,n)));const p=r(prior),mask='sixflat-all-root-signed-projection.json',codes=r(mask).excluded_canonical_orbits;
 if(!Array.isArray(p.pending)||p.case!=='bare-P1-in-marked-six-flat'||codes.length!==382||p.pending.some(q=>q[0][0]!==314||q[0][1]!==p.root_total))throw Error('Wrong root or input ledger');
 const c=applySixMask(readSixFlatContext(dir),codes),rec={case:p.case,root_total:p.root_total,wave:p.wave+1,mask,...runSixTree(signedSixFlatNode,c,p.pending,cap)};writeFileSync(out,JSON.stringify(rec)+'\n');
}
