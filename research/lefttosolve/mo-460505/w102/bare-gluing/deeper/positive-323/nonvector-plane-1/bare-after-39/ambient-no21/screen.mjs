import {readFileSync,writeFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {prepare,propagatePoint} from '../screen-bare-p1.mjs';
import {signedPlaneFrontier} from '../aperiodic-signed-plane-frontier.mjs';
import {translatedFragmentScreen} from '../../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
import {findAmbientObstruction} from '../ambient-generation.mjs';
import {makeAmbientProbe} from '../ambient-witness-cache.mjs';
export function implicationPropagation(baseStep,edges){const N=2187;return function propagate(optional,mandatory,flags,mask,input,glue,A,period){const state=new Map(input),added=[],hoc=new Set();let conflict=null;
 function insert(d,t,reason){if(t===d||t===A.neg[d]){conflict=['degenerate-signed-line',d,t,reason];return false;}const es=[...new Set([d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])],k=Math.min(...es)*N+t;for(const e of es){const b=e*N+t;if(mask[b>>3]>>(b&7)&1||state.has(e)&&state.get(e)!==t){conflict=['exhibited-signed-conflict',d,t,e,reason];return false;}}if(t&&state.get(A.rep[t])===0||!t&&[...state].some(([e,v])=>v&&A.rep[v]===d)){conflict=['closed-nine-short-hole',d,t,reason];return false;}const nw=es.some(e=>!state.has(e));for(const e of es)state.set(e,t);if(nw)added.push([d,t,reason]);return nw;}
 for(const [d,t]of [...state]){insert(d,t,['original-or-branch']);if(conflict)return {points:mandatory,terminal:conflict,signSteps:[]};}
 for(let round=0;round<=1093;round++){let changed=false;for(const [d,t]of state){const k=Math.min(d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)])*N+t;if(hoc.has(k))continue;hoc.add(k);for(const y of edges.get(k)??[]){changed=insert(Math.floor(y/N),y%N,['certified-implication',k,y])||changed;if(conflict)return {terminal:conflict,points:mandatory,signSteps:[]};}}
 const q=baseStep(optional,mandatory,flags,mask,state,glue,A,period);if(q.terminal)return {...q,signSteps:[]};
 let geom=false;for(const [d,t,reason]of q.signSteps){geom=insert(d,t,reason)||geom;if(conflict)return {terminal:conflict,points:q.points,signSteps:[]};}
 if(!changed&&!geom)return {...q,signSteps:added};
 }throw Error('signed closure failed to converge');};}
export function prepareAmbientContext(dir,maskPath){
const read=x=>JSON.parse(readFileSync(join(dir,x))),hash=b=>createHash('sha256').update(b).digest('hex');
const c=prepare(),mask=readFileSync(maskPath),edges=new Map(read('ambient-mining/signed-gluing/complete-census-636579.json').edges);
if(hash(mask)!=='f3d06b8e9b0feb33468629be4acaa229e9ebd616312073c11a5a08f7dd966d42'||c.base.includes(21)||c.row[21]===2||edges.size!==353)throw Error('incorrect unconditional or root input');
const old=read('ambient-frontier-bank-manifest.json'),known=old.blocks.flatMap(b=>read(b.path).rows);
if(hash(JSON.stringify(known))!==old.canonical_sha256)throw Error('wrong earlier signed clauses');
const mf=read('ambient-mining/signed-closure-clause-manifest.json'),newer=[];
for(const b of mf.blocks){const raw=readFileSync(join(dir,'ambient-mining',b.path));if(hash(raw)!==b.sha256)throw Error('extra clause checksum');newer.push(...JSON.parse(raw).rows);}
if(newer.length!==8453)throw Error('incorrect additional signed clauses');
const allowed=Uint8Array.from(c.row,v=>v===2?0:1);allowed[21]=0;
const context={A:c.A,initial:c.initial,absolute:mask,allowed,glue:translatedFragmentScreen(c.fragments,c.physical),propagate:implicationPropagation(propagatePoint,edges),clauses:[...known,...newer],probe:makeAmbientProbe(findAmbientObstruction,known.map(v=>v.witness.seed))};
return {context,root:{points:c.base,signs:[]},geometry:c};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href){
const [dir,maskPath,loText,hiText,output]=process.argv.slice(2),lo=Number(loText),hi=Number(hiText);
if(!output||!Number.isInteger(lo)||!Number.isInteger(hi)||lo<0||hi>673||hi<=lo)throw Error('Expected STUDY_DIR MASK_RAW START STOP RESULT');
const {context,root}=prepareAmbientContext(dir,maskPath);
const read=x=>JSON.parse(readFileSync(join(dir,x)));

const first=signedPlaneFrontier(context,root,null,1).nodes[0],frozen=read('ambient-no21/root.json');
if(first.axis!==41||first.options.length!==673||JSON.stringify(first)!==JSON.stringify(frozen.root))throw Error('ambient pencil changed');
const children=[];
for(const total of first.options.slice(lo,hi)){
 const data=signedPlaneFrontier(context,root,[[[41,total]]],1).nodes[0];
 if(data.path.length!==1||data.path[0][0]!==41||data.path[0][1]!==total)throw Error('corrupted root path');
 children.push(data);
}
writeFileSync(output,JSON.stringify({sample:323,condition:'21 outside canonical P1',scope:'first complete signed pencil',lo,hi,children})+'\n');

}
