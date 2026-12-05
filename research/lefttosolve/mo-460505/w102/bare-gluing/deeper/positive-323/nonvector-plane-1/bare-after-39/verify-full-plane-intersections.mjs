import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
export function verifyFullPlaneTrace(A,original,sets,mask,trace){
  const {plus,minus,axis,rep,neg}=A,table=new Map(original),nonshort=new Set();
  for(const [d,t] of original)if(t){nonshort.add(d);nonshort.add(rep[t]);}
  function check(ok,msg){if(!ok)throw Error(msg);}
  function add(d,t,commit){
    if(d===0||t===d||t===neg[d])return 'degenerate';
    if(t!==0&&table.get(rep[t])===0||t===0&&nonshort.has(d))return 'short-hole-conflict';
    const orbit=[d,rep[plus(d,t)],rep[minus(d,t)]];
    for(const e of orbit){
      const k=2187*e+t;
      if(table.has(e)&&table.get(e)!==t)return 'unequal-sums';
      if(mask[k>>3]&(1<<(k&7)))return 'forbidden-cell';
    }
    if(commit){for(const e of orbit){table.set(e,t);if(t)nonshort.add(e);}if(t)nonshort.add(rep[t]);}
    return null;
  }
  function verifyStep(rec,terminal){
    const seed=rec.seed;check(seed.length===3&&new Set(seed).size===3,'bad ambient seed');
    const needed=rec.kind==='capacity'?rec.points:[...rec.intersection,rec.outside],seen=new Set(seed),points=seed.slice();
    for(let i=1;i<points.length&&!needed.every(x=>seen.has(x));i++)for(let j=0;j<i;j++){
      const x=points[i],y=points[j],t=table.get(axis(x,y));if(t===undefined)continue;
      const z=minus(t,plus(x,y));if(!seen.has(z)){seen.add(z);points.push(z);}
    }
    check(needed.every(x=>seen.has(x)),'recorded point does not follow from the ambient seed');
    if(rec.kind==='capacity'){check(terminal&&new Set(needed).size===28,'wrong capacity proof');return;}
    const T=new Set(sets[rec.plane].map(x=>plus(x,rec.shift)));
    check(T.size===27&&!T.has(rec.outside)&&rec.intersection.every(x=>T.has(x)),'invalid translated native incidence');
    const I=[...new Set(rec.intersection)];
    if(rec.kind==='intersection-at-least-four'){check(terminal&&I.length>=4,'missing fourth common point');return;}
    check(I.length===3,'common line must have three points');
    const t=plus(I[0],plus(I[1],I[2])),d=axis(I[0],I[1]);check(t===rec.t&&d===rec.d,'wrong forced common line');
    const conflict=add(d,t,!terminal);
    if(terminal)check(rec.kind==='incompatible-common-line'&&conflict!==null,'alleged common line actually compatible');
    else check(!conflict,'invalid interior deduction');
  }
  for(const q of trace.deductions)verifyStep(q,false);
  if(trace.terminal)verifyStep(trace.terminal,true);
  return {deductions:trace.deductions.length,certified_terminal:trace.terminal?.kind||null,signed_axes_after:table.size};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [censusPath,tracePath]=process.argv.slice(2),c=prepare(),t=JSON.parse(readFileSync(tracePath));
 const model=JSON.parse(readFileSync(censusPath)).survivors.find(r=>r.period===t.period);
 const mask=Buffer.from(c.absolute);for(const d of [148,1266,1297]){const k=d*2187+1834;mask[k>>3]|=1<<(k&7);}
 console.log(JSON.stringify(verifyFullPlaneTrace(c.A,[...c.initial,[model.period,0]],[c.fragments[0][1],model.points],mask,t)));
}
