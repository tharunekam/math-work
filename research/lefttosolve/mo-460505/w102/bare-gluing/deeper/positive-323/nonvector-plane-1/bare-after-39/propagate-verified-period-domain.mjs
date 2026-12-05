import {readFileSync,writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {dirname,join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {prepare,propagatePoint} from './screen-bare-p1.mjs';
import {translatedFragmentScreen} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
export function pointDomainWithPeriods(A,base,original,absolute,physical,fragments,glue,propagate,models,clauses,low,high){
 const row=physical.subarray(2*2187,3*2187),permit=(d,points)=>models.some(m=>m.period===d&&points.every(x=>m.points.includes(x))),negatives=[],hist={},rows=[];
 const independent=new Map();for(const c of clauses){if(!c.cells.length)throw Error('bare specimen contradiction');const first=c.cells[0];if(!independent.has(first))independent.set(first,[]);independent.get(first).push(c);}
 for(let p=low;p<high;p++)if(!row[p]){
   const r=propagate(p,base,row,absolute,original,glue,A,permit),signs=new Map(original);for(const [d,t] of r.signSteps)for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])signs.set(e,t);
   let terminal=r.terminal;
   if(!terminal&&r.signSteps.length){
     const active=new Set([...signs].map(([d,t])=>2187*Math.min(d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)])+t));
     for(const l of active){const c=(independent.get(l)||[]).find(c=>c.cells.every(y=>active.has(y)));if(c){terminal=['ambient-capacity-clause',c.cells,c.witness];break;}}
   }
   if(terminal)negatives.push({p,terminal,points:r.points,steps:r.steps,signed_steps:r.signSteps});else rows.push([p,r.points,r.signSteps.map(([d,t])=>[d,t])]);
   const category=terminal?String(terminal[0]):'points-'+r.points.length;hist[category]=(hist[category]||0)+1;
 }
 return {start:low,end:high,possible_periods:models.map(m=>m.period),negative:negatives,histogram:hist,open:rows};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [census,certificate,manifest,lowest,highest,out]=process.argv.slice(2),read=p=>JSON.parse(readFileSync(p)),c=prepare(),low=Number(lowest),high=Number(highest);
 if(!out||!Number.isSafeInteger(low)||!Number.isSafeInteger(high)||low<0||high>2187||low>=high)throw Error('Expected CENSUS PROVED_PERIOD_DOMAIN CLAUSE_MANIFEST LOW HIGH OUTPUT');
 const proved=read(certificate),periods=proved.remaining_periods;if(!Array.isArray(periods))throw Error('Wrong period domain ledger');
 const candidates=read(census).survivors.filter(p=>periods.includes(p.period));if(candidates.length!==periods.length)throw Error('Missing periodic point set');
 const root='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json';
 const mask=inflateSync(Buffer.from(read(root).bitmask_zlib_base64,'base64'));if(createHash('sha256').update(mask).digest('hex')!=='25844c402366d5525b036863500e6b0c738f8dbc83e12b1f1ae90c6715813048')throw Error('Incorrect absolute mask');
 const mf=read(manifest),clauses=mf.blocks.flatMap(b=>read(join(dirname(manifest),b.path)).rows);if(createHash('sha256').update(JSON.stringify(clauses)).digest('hex')!==mf.canonical_sha256)throw Error('Wrong ambient clause bank');
 const r=pointDomainWithPeriods(c.A,c.base,c.initial,mask,c.physical,c.fragments,translatedFragmentScreen(c.fragments,c.physical),propagatePoint,candidates,clauses,low,high);writeFileSync(out,JSON.stringify(r)+'\n');
}
