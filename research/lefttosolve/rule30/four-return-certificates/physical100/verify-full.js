'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict'),crypto=require('node:crypto');
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));
const old=read('inputs.json'),extra=read('all32-inputs.json'),expected=read('result-full.json');
const upper=require('./period-map-100.js'),transfer=require('./segmented-map-100.js'),tables=require('./front-transfer-table.js');
function blob(bytes){return crypto.createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');}
const source=blob(fs.readFileSync(path.join(__dirname,'segmented-map-100.js')));
function aggregate(oldRows,newRows,source,firstGround,secondGround){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 return oldRows.map((a,i)=>{
  const b=newRows[i].record, u=a.segment,v=b.segment;
  if(a.source!==source||b.source!==source||a.end!==firstGround[i].blob||!eq(b.end,[firstGround[i].blob,secondGround[i].blob])||a.begin!==(i?firstGround[i-1].blob:null)||!eq(b.begin,i?[firstGround[i-1].blob,secondGround[i-1].blob]:null))throw Error('source or ground at '+i);
  if(u.index!==i||v.index!==i||u.lo!==v.lo||u.hi!==v.hi||u.starts.length!==8||v.starts.length!==24||u.samples.length!==v.samples.length)throw Error('interval '+i);
  return {...u,starts:[...u.starts,...v.starts],samples:u.samples.map((p,j)=>{const q=v.samples[j];if(p.aligned!==q.aligned||p.requested!==q.requested||p.lower!==q.lower||p.lanes.length!==8||q.lanes.length!==24)throw Error('sample '+i+','+j);return {...p,lanes:p.lanes.concat(q.lanes)}})};
 });
}
for (const x of extra.segments) assert.equal(blob(Buffer.from(JSON.stringify(x.record)+'\n')),x.blob);
const intervals=aggregate(old.segments,extra.segments,source,old.ground,extra.ground);
if(process.argv[2]==='segment'){
 const i=Number(process.argv[3]);
 if(!Number.isInteger(i)||i<0||i>=16)throw Error('expected segment number 0 through 15');
 const ground=j=>{const a=old.ground[j].record,b=extra.ground[j].record;assert.equal(a.time,b.time);assert.deepEqual(a.state.slice(0,3),b.state.slice(0,3));return {time:a.time,lane_starts:a.lane_starts.concat(b.lane_starts),state:a.state.concat(b.state.slice(3))};};
 const end=ground(i),begin=i?ground(i-1):{time:0,lane_starts:end.lane_starts,state:[0,0,0,...end.lane_starts]};
 const starts=old.old.states_at_base_periods.slice(8,32),times=old.old.results[0].residues.map(t=>t%2**36);
 assert.deepEqual(transfer.segment(tables,upper,times,i,begin,end,starts),extra.segments[i].record.segment);
}
const ranked=old.old.results[0].residues.flatMap(m=>[m,m+2**40]).sort((a,b)=>a-b);
const packed=transfer.initialOrbit(upper,intervals,ranked);
const checked=require('./scalar-full.js').verify(intervals,old.old,old.independent160);
assert.deepEqual(packed.rows,checked.rows);assert.deepEqual(packed.block_starts,checked.states);assert.deepEqual(checked,expected);
console.log(JSON.stringify({joins:checked.joins,rows:checked.rows.length,period:checked.period,remaining:checked.survive,upper:checked.upper,density:[checked.upper_Banach_numerator,checked.upper_Banach_denominator],H2_boundary_through_multiplier:checked.H2_boundary_through_multiplier}));
