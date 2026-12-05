'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const manifestPath=process.argv[2]??'manifest.json',M=JSON.parse(fs.readFileSync(manifestPath)),dir=path.dirname(manifestPath);
if(M.schema!=='w67-s11-e98-total-v1')throw Error('manifest schema');
function bytes(name){if(!M.files[name])throw Error('unregistered file '+name);const b=fs.readFileSync(path.join(dir,name)),h=crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');if(h!==M.files[name])throw Error('wrong source '+name);return b;}
function json(name){return JSON.parse(bytes(name));}
function algorithm(name,entry){const body=bytes(name).toString('utf8');return Function('module','require',body+'\nreturn '+entry)({},require);}
const baseline=algorithm('check-98.cjs','replay98'),epochs=algorithm('check-epochs.cjs','replayEpochs'),joint=algorithm('check-legacy-joint.cjs','replayJoint'),direct=algorithm('check-joint.cjs','replayUnified');
const coverage=Array(1097).fill(false),present=new Set,byEpoch=new Map,totals={};
function note(n,status){if(!Number.isInteger(n)||n<0||n>=1097)throw Error('unknown case');present.add(n);coverage[n]||=status;}
const basePackets=M.baselines.map(json),b=baseline(basePackets);if(b.cohort!==1097)throw Error('wrong boundary size');
const left=new Set(b.unresolved);for(const p of basePackets)for(let i=p.first;i<p.stop;i++)note(i,!left.has(i));totals.baseline=b.excluded;
const e=M.epochs.map(name=>{let r=json(name);byEpoch.set(M.files[name],r);return r;}),echeck=epochs(e);for(const r of echeck.rows)note(r.global,r.excluded);totals.epoch=echeck.rows.filter(r=>r.excluded).length;
const jf=M.joints.map(json),jcheck=joint(jf.map(r=>{const b=byEpoch.get(r.base_epoch);if(!b)throw Error('missing preceding epoch');return [r,b];}));for(const z of jcheck)note(z.global,z.excluded);totals.joint=jcheck.filter(r=>r.excluded).length;
const verifySplit=algorithm('check-split.cjs','replaySplits');const extraChecks=verifySplit(M.splits.map(json));for(const q of extraChecks)note(q.num,q.excluded);totals.splits=extraChecks.filter(x=>x.excluded).length;
const u=new Set;let count=0;for(const file of M.unified){const p=json(file),rows=p.rows;
 if(p.schema!=='w67-s11-native-unified-chunk-v1'||!Number.isInteger(p.first)||!(p.stop>p.first)||rows.length!==p.stop-p.first||rows.some((r,i)=>r.num!==p.first+i))throw Error('bad chunk '+file);
 for(const r of rows){if(u.has(r.num))throw Error('duplicate direct row');u.add(r.num);}const c=direct(rows);for(const r of c.rows)note(r.num,r.excluded);count+=c.excluded;}
totals.unified=count;const missing=coverage.flatMap((_,i)=>present.has(i)?[]:[i]),unresolved=coverage.flatMap((b,i)=>b?[]:[i]);const report={cohort:1097,checked:present.size,excluded:coverage.filter(Boolean).length,missing,unresolved,source_totals:totals};console.log(JSON.stringify(report,null,2));
if(present.size!==1097||report.excluded!==M.excluded||JSON.stringify(unresolved)!==JSON.stringify(M.unresolved))throw Error('incomplete coverage or result disagreement');
