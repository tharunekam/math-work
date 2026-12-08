'use strict';
const {parseExact}=require('./price.cjs');
const {issue}=require('./price-selected-moments.cjs');
const {initialize,solve}=require('./active-pair-margin.cjs');
function replay(cert,data,star,dense,strata,packets){
  const state=initialize(star,dense,strata,[]),keys=new Set();
  for(const p of packets)for(const r of p.selected.rows){
    const k=r.profile.join(',');if(keys.has(k))throw Error('reused active profile '+k);keys.add(k);
  }
  const verified=issue(cert,data,keys),byKey=new Map(verified.rows.map(r=>[r.profile.join(','),r]));
  let previous=solve(state,data);
  const best=r=>r.reduce((x,y)=>x.upper<y.upper?x:y).upper;
  for(const [i,p] of packets.entries()){
    if(p.round!==i||best(previous)!==p.before)throw Error('missing round or incorrect initial bound '+i);
    const demanded=new Set(previous.flatMap(v=>v.active.filter(a=>a.profile&&!state.ref.has(a.profile.join(','))).map(a=>a.profile.join(','))));
    if(demanded.size!==p.selected.rows.length)throw Error('active support '+i);
    for(const row of p.selected.rows){const k=row.profile.join(','),r=byKey.get(k);
      if(!demanded.delete(k)||!r||r.maximum!==row.maximum||r.labelled!==row.labelled||r.marked!==row.marked||r.witness!==row.witness)
        throw Error('independent active row mismatch '+i+' '+k);
      state.ref.set(k,BigInt(r.maximum));
    }
    previous=solve(state,data);if(best(previous)!==p.after)throw Error('incorrect new bound '+i);
    for(let j=0;j<previous.length;j++){const a=previous[j],b=p.feasible_certificates[j];
      for(const field of ['disjoint_sign','stationarity_sign','numerators','denominator','upper','lower','dual','dual_denominator','active'])
        if(JSON.stringify(a[field])!==JSON.stringify(b[field]))throw Error('exact certificate mismatch '+field);
    }
  }
  return {rounds:packets.length,unique_repriced_profiles:keys.size,marked:verified.rows.reduce((s,r)=>s+r.marked,0),labelled:verified.rows.reduce((s,r)=>s+r.labelled,0),ordered_checks:verified.ordered_checks,recomputed_upper:best(previous),sign_certificates:previous};
}
module.exports={replay};
if(require.main===module){
  const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path'),raw=fs.readFileSync(process.argv[2]);
  if(crypto.createHash('sha256').update(raw).digest('hex')!=='36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625')throw Error('incorrect certificate');
  const read=x=>JSON.parse(fs.readFileSync(path.join(__dirname,x)));
  const packets=fs.readdirSync(path.join(__dirname,'active-moments')).filter(x=>/^round-\d+\.json$/.test(x)).map(x=>read('active-moments/'+x)).sort((a,b)=>a.round-b.round);
  console.log(JSON.stringify(replay(parseExact(raw.toString('utf8')),read('joint-pair-moments.json'),read('envelope-3.json'),Array.from({length:8},(_,i)=>read('dense-'+(i+16)+'.json')),Array.from({length:5},(_,i)=>read('pair-price-'+(i+19)+'.json')),packets),null,2));
}
