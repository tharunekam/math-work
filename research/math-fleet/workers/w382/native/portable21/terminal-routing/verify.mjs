/** Run against the immutable support checkout containing mixed-front and the 33,840 sorted words. */
import {readFileSync} from 'node:fs';
import {resolve,join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {decodeFootprint} from '../footprint20/codec.mjs';
const root=resolve(process.argv[2]),dir=join(root,'census/opposed20/difference-trace/independent/mixed-front');
const api=await import(pathToFileURL(join(dir,'mixed.mjs')));
const count=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
const words=Buffer.from(readFileSync(join(dir,'first-cut-33840/words.b64'),'utf8').trim(),'base64');
assert.equal(createHash('sha256').update(words).digest('hex'),'68740a7ef29147f93a467caa613a878ec74b00d7d058a89bc7b97f03b303a481');
const fp=decodeFootprint(Buffer.from(readFileSync(new URL('../footprint20/decision.b64',import.meta.url),'utf8'),'base64'));
const cap=api.cap23(),table=api.prepareMixed(fp);
const cases=readFileSync(new URL('../terminal-far/contexts.tsv',import.meta.url),'utf8').trim().split(/\r?\n/);
const terminals=new Set(cases.map(line=>line.split(/\s+/).slice(0,2).join(','))),seen=new Set();
const result={lefts:33840,physicalPositive:0,firstCutSurvivors:0,fullNearAssignments:0,freeAssignments:0,
  tailCuts:0,terminalReferences:0,distinctTerminals:0,worstDemandClasses:{}};
const router={visit(left,p,available){
  result.firstCutSurvivors++;
  const extra=available^p;
  for(let rest=extra;;rest=(rest-1)&extra){
    result.fullNearAssignments++;
    const t=p|rest,board=BigInt(left)|(BigInt(t)<<45n);
    let free=true;
    for(let d=1n;d<=22n;d++)if(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d))){free=false;break;}
    if(free){
      result.freeAssignments++;
      const need=20-count(t),far=api.availAfterInsertion(left,t)[1];
      if(cap[far]<need)result.tailCuts++;
      else{
        const key=left+','+t;assert(terminals.has(key));
        seen.add(key);result.terminalReferences++;
        result.worstDemandClasses[need]=(result.worstDemandClasses[need]||0)+1;
      }
    }
    if(!rest)break;
  }
}};
const tested=api.scanMixed(words,{first:0,stop:33840,prior:0},table,cap,0,33840,router);
result.physicalPositive=tested.counts.incidences;result.distinctTerminals=seen.size;
assert.deepEqual(result,JSON.parse(readFileSync(new URL('native-receipt.json',import.meta.url))));
console.log(JSON.stringify(result,null,2));
