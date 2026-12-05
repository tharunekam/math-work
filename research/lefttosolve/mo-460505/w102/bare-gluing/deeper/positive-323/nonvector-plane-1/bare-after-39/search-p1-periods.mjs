import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {engine} from '../conditional-39/native-host-check/marked-62/partner-domains.mjs';
import {nativeRows} from '../conditional-39/native-host-check/marked-62/census-native-marked-62.mjs';
import {nativeSupportScreen} from '../conditional-39/native-host-check/marked-62/native-support-screen.mjs';
import {translatedFragmentScreen,combineNativeAndFragments} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
export function periodCensus(R,row,mask,original,A){
 const {plus,minus,axis,rep,neg}=A,knownLong=new Uint8Array(2187);
 for(const [d,t] of original)if(t){knownLong[d]=1;knownLong[rep[t]]=1;}
 const records=[],survivors=[];
 const excluded=d=>{const k=2187*d;return !!(mask[k>>3]>>(k&7)&1);};
 for(let d=1;d<2187;d++)if(rep[d]===d){
  if(knownLong[d]||excluded(d)){records.push({d,obstruction:'certified-long'});continue;}
  const coset=x=>[x,plus(x,d),minus(x,d)],cs=x=>Math.min(...coset(x));
  const base=new Set(R.map(cs));
  if(base.size<8||base.size>9)throw Error('Unexpected orbit multiplicity for nine original members');
  const fixed=[...base].flatMap(coset);
  const forbidden=fixed.find(x=>row[x]===2);
  if(forbidden!==undefined){records.push({d,obstruction:'fixed-exterior',point:forbidden});continue;}
  const extra=base.size===9?[null]:Array.from({length:2187},(_,i)=>i).filter(x=>cs(x)===x&&!base.has(x));
  const h={};let passed=0;
  for(const y of extra){
   const P=y===null?fixed:[...fixed,...coset(y)],I=new Set(P);
   if(I.size!==27)throw Error('Candidate set cardinality');
   let reason=P.some(x=>row[x]===2)?'exterior':null;
   const groups=new Map();
   for(let i=1;i<P.length&&!reason;i++)for(let j=0;j<i;j++){
    const a=P[i],b=P[j],e=axis(a,b),p=plus(a,b),t=original.get(e);
    if(t!==undefined&&!I.has(minus(t,p))){reason='bare-pair';break;}
    if(!groups.has(e))groups.set(e,[]);
    groups.get(e).push(p);
   }
   if(!reason)for(const [e,ps] of groups)if(e!==d&&ps.length>3){reason='second-period-or-impossible-overlap';break;}
   if(!reason)for(const [e,ps] of groups){
    let ok=false;
    for(const z of P){
      const t=plus(ps[0],z),side=[e,rep[plus(e,t)],rep[minus(e,t)]];
      if(t===e||t===neg[e]||t&&rep[t]===d||!t&&knownLong[e]||
        side.some(q=>{const k=q*2187+t;return original.has(q)&&original.get(q)!==t||mask[k>>3]>>(k&7)&1||t&&(groups.get(q)?.length||0)!==ps.length;}))continue;
      if(ps.every(p=>I.has(minus(t,p)))){ok=true;break;}
    }
    if(!ok){reason='no-consistent-signed-pair';break;}
   }
   if(reason)h[reason]=(h[reason]||0)+1;
   else {passed++;survivors.push({period:d,extra_coset:y,points:P.slice().sort((a,b)=>a-b)});}
  }
  records.push({d,required_cosets:base.size,extensions:extra.length,rejections:h,survivors:passed});
 }
 return {record_count:records.length,records,survivors};
}
export function properHulls(P,frame){
 const {state,axis,minus,plus}=frame;
 const ix=new Map(P.map((v,i)=>[v,i])),n=P.length,T=Array.from({length:n},()=>new Int16Array(n).fill(-1));
 for(let i=1;i<n;i++)for(let j=0;j<i;j++){const d=axis(P[i],P[j]),t=state[d];if(t<0)continue;
  const z=ix.get(minus(t,plus(P[i],P[j])));if(z===undefined)return ['fixed-exterior',P[i],P[j],t];T[i][j]=T[j][i]=z;}
 for(let i=2;i<n;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
  if(T[i][j]<0||T[i][k]<0||T[j][k]<0||T[i][j]===k)continue;
  const pts=[k,j,i],seen=new Uint8Array(n);for(const x of pts)seen[x]=1;
  let open=false;
  for(let u=1;u<pts.length&&!open&&pts.length<27;u++)for(let v=0;v<u;v++){
   const z=T[pts[u]][pts[v]];
   if(z<0){open=true;break;}
   if(!seen[z]){seen[z]=1;pts.push(z);}
  }
  if(!open&&pts.length<27)return ['proper-fixed-subsystem',pts.map(z=>P[z])];
 }
 return null;
}
export function periodicSearch(ctx,model,budget,prior) {
 const {E,allowed,banks,mk}=ctx,period=model.period;
 const checkSubsystem=Function('return '+ctx.hullFunction)();
 const pending=prior?prior.pending.slice():[[]],records=prior?prior.records.slice():[],candidates=prior?prior.candidates.slice():[];
 const cache=new Map(),key=p=>JSON.stringify(p);let processed=0;
 function visit(path){
  const k=key(path);if(cache.has(k))return cache.get(k);
  let bs,ass;
  if(!path.length){bs=banks;ass=[[period,0]];}
  else{const par=visit(path.slice(0,-1));if(par.terminal)throw Error('Invalid prior branch.');bs=par.rows;ass=[...par.ass,path.at(-1)];}
  const out=E.check(null,allowed,[],ass,mk(bs,{withIds:true,propagateSigned:true}),true);
  const terminal=out.terminal||checkSubsystem(model.points,out.frame);
  let rows;
  if(!terminal){rows=bs.map((rr,i)=>{const ok=new Set(out.native.survivorIds[i]);return rr.filter(r=>ok.has(r.id));});}
  const r={terminal,rows,ass,best:out.best,state:!terminal&&!out.best?out.frame.state:null};
  cache.set(k,r);return r;
 }
 while(pending.length && processed++<budget){
  const path=pending.pop(),res=visit(path);
  if(res.terminal){records.push([path,'EXCLUDED',res.terminal]);continue;}
  if(!res.best){
    const signs=Array.from(res.state).map((t,d)=>[d,t]).filter(([,t])=>t>=0);
    candidates.push({path,signs});
    records.push([path,'LOCAL_CANDIDATE']);
    continue;
  }
  const [d,opts]=res.best;records.push([path,'SPLIT',d,opts]);
  for(let j=opts.length-1;j>=0;j--)pending.push([...path,[d,opts[j]]]);
 }
 return {period,records,pending,candidates,status:pending.length?'PENDING':candidates.length?'LOCAL_CANDIDATE':'EXCLUDED'};
}
const supports=Array.from({length:36},(_,i)=>i);
const catalogue=()=>JSON.parse(readFileSync('research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/conditional-39/signed-input-39.json')).catalogue;
function exactState(c,model){
 const nonshort=[];
 for(let d=1;d<2187;d++){const k=2187*d;if(c.absolute[k>>3]>>(k&7)&1)nonshort.push(d);}
 const data={base:{points:model.points},records:[]};
 const E=engine({catalogue:catalogue(),certified_nonshort:nonshort},data,{}, {signed_native_table:[]},c.absolute,
   {periods:true,partition:true,exterior:true,packing:true,exactTail:true});
 const allowed=new Uint8Array(2187);for(const x of model.points)allowed[x]=1;
 return {E,allowed};
}
function nativeStage(c,model,bs){
 const {E,allowed}=exactState(c,model),line=[[model.period,0]];
 const glue=translatedFragmentScreen(c.fragments,c.physical),stage=E.check(null,allowed,[],line,glue);
 if(stage.terminal)return {record:{period:model.period,fragment_obstruction:stage.terminal}};
 const all=bs||nativeRows(supports),banks=[],counts=[],ids=[];
 for(const s of supports){
  const rows=all.get(s),r=E.check(null,allowed,[],line,combineNativeAndFragments(nativeSupportScreen([rows],{withIds:true}),glue));
  // In this stage only the host's point consequences are used; all 27 points are already fixed.
  if(r.terminal){
   if(r.terminal[0]!=='empty-native-support')return {record:{period:model.period,individual_geometric_conflict:s,obstruction:r.terminal}};
   counts.push(0);ids.push([]);banks.push([]);
  }else{
   const picked=new Set(r.native.survivorIds[0]);
   counts.push(picked.size);ids.push([...picked]);banks.push(rows.filter(m=>picked.has(m.id)));
  }
 }
 if(counts.includes(0))return {record:{period:model.period,native_counts:counts,empty_support:supports[counts.indexOf(0)]}};
 const mk=(r,opts)=>combineNativeAndFragments(nativeSupportScreen(r,opts),glue);
 const coupled=E.check(null,allowed,[],line,mk(banks,{withIds:true,propagateSigned:true}));
 return {record:{period:model.period,native_counts:counts,coupled_obstruction:coupled.terminal,coupled_pair_domain:coupled.best},
  context:{E,allowed,banks,mk,checkSubsystem:properHulls}};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [mode,a,b,path,prev]=process.argv.slice(2),c=prepare();
 const census=periodCensus(c.base,c.row,c.absolute,c.initial,c.A);
 if(mode==='census'&&a&&!b){writeFileSync(a,JSON.stringify(census)+'\n');}
 else if(mode==='project'&&a&&!b){const bs=nativeRows(supports);const out=census.survivors.map(p=>nativeStage(c,p,bs).record);writeFileSync(a,JSON.stringify(out)+'\n');}
 else if(mode==='tree'&&path){
  const period=Number(a),budget=Number(b),model=census.survivors.find(p=>p.period===period);
  if(!model||!Number.isSafeInteger(budget)||budget<1)throw Error('Invalid periodic subcase');
  const {record,context}=nativeStage(c,model);
  if(!context||record.coupled_obstruction)throw Error('Subcase already excluded by projection');
  const previous=prev?JSON.parse(readFileSync(prev)):undefined;
  if(previous&&previous.period!==period)throw Error('Wrong prior');
  const result=periodicSearch(context,model,budget,previous);writeFileSync(path,JSON.stringify(result)+'\n');
  console.log(JSON.stringify({period,nodes:result.records.length,status:result.status,candidates:result.candidates.length,pending:result.pending.length}));
 }else throw Error('Expected census OUTPUT, project OUTPUT, or tree PERIOD NODE_BUDGET OUTPUT [PRIOR].');
}
