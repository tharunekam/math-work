'use strict';
function verify(read,L,fullInputs=false) {
 const mod=s=>{const m={exports:{}};new Function('module','require',s)(m,{main:null});return m.exports;};
 const json=k=>JSON.parse(read(k)),same=(a,b,s)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(s);};
 const tables=json('row-intervals.json'),data=json('natural/samples.json')[0];
 const change=L!==54;
 if(!Object.hasOwn(tables,L)||data.f.length!==49||data.f.some((v,i)=>v!==i))throw Error('unknown input');
 const base=read('baseline-source.js');const record='module.exports=injectStats(applyPhysical(module.exports,'+JSON.stringify(tables)+'));';
 if(base.split(record).length!==2)throw Error('unbound moment table');
 same(mod(read('natural/core.js')).certify(49,data.f,data.scale.map(BigInt),data.u.map(BigInt),data.w.map(BigInt)),data.z,'natural true scale and operator enclosure');
 same(mod(read('natural/all-eigenvalues.js')).certifiedSpectrum(data),data.axes,'all characteristic-polynomial eigenvalue brackets');
 const axes=data.axes.axes,br=axes.flatMap(a=>a.brackets).sort((a,b)=>a[0]-b[0]);
 if(axes.length!==2||axes[0].parity!==-1||axes[1].parity!==1||axes[0].brackets.length!==24||axes[1].brackets.length!==25||br.length!==49||br[0][0]>0||br[0][1]<0||br[1][0]<=0||br.some(x=>x[0]>x[1])||data.z.centeredMatrixOperatorError!=='2e-11')throw Error('centered spectrum');
 const cum=[0];for(const a of br.slice(1))cum.push(cum.at(-1)+a[0]);
 same(cum,json('natural-small-eigenvalue-prefixes.json'),'eigensum');if(base.split('module.exports=kyFan(module.exports,'+JSON.stringify(cum)+');').length!==2)throw Error('spectral table binding');
 const raw={};for(const k of json('pack-names.json')){const s=json('stock/'+k);for(const [name,value]of Object.entries(s)){if(Object.hasOwn(raw,name)&&raw[name]!==value)throw Error('ambiguous packed original');raw[name]=value;}}
 const rawRead=k=>{let s;if(k.startsWith('graph/'))s=raw[k.slice(6)];else s=read('angular/'+(k==='angular/degree49.json'?'degree49.json':k));if(typeof s!=='string')throw Error('absent '+k);return s;};
 const reader=k=>rawRead('graph/kernel/inputs/'+k);
 const goal=JSON.parse(reader('calibration49.json')).normalized.find(x=>x[0]===49)[2];if(goal!=='1193333115437')throw Error('goal');
 const registry=fullInputs?mod(reader('verify-inputs.js')).verify(reader):null;
 const shell=mod(rawRead('graph/kernel/shell49.js')).open(reader),old=JSON.parse(shell.A.low['source-and-inputs.json']).sources,graph=mod(old['exact-energy-path.js']);
 let effective=base,gridCount=0;
 if(change){
   const c=mod(read('natural-scale.js')).integerScales(49),calc=mod(read('physical-grid.js')).priceGrid,expected=json('used-labels-'+L+'.json');
   for(const [i,w]of tables[L].entries()){const z=calc(49,L,w.lo,w.hi,c,graph);same(z.values,expected[i],'used-label extrema '+L+'/'+i);gridCount++;
     if(!z.edge||z.edge.terminals!==1||!z.edge.peak)throw Error('exact DP terminal');}
   if(L===46)return mod(read('verify-46.js')).verify46({read,mod,json,same,c,graph,base,rawRead,cov:mod(read('cover-model.js')).coverModel,expected,registry,gridCount,goal});
   let active=expected;
   if(L===48){const calc=mod(read('site-moments.js')).priceGrid,initial=mod(read('site-bounds.js')).sites,refine=mod(read('reflected-boxes.js')).reflectedBoxes,geo=json('site-calibration-48.json'),arch=json('site-moments-48.json'),own=[];
    for(const D of Object.keys(geo).map(Number).sort((a,b)=>a-b)){const original=initial(c,L,graph,D),fold=refine(c,L,graph,D,original);same({original,fold},geo[D],'reversal even coordinate interval');for(const w of expected)own.push({...calc(49,L,w.lo,w.hi,c,graph,fold).values,scaleDelta:D});}
    same(own,arch,'all reversal-even moment tables');active=[...expected,...own];
   }
   if(L===50){const calc=mod(read('site-moments.js')).priceGrid,sites=mod(read('site-bounds.js')).sites,box=json('site-calibration-50.json'),arch=json('site-moments-50.json'),own=[];
    for(const key of Object.keys(box).map(Number).sort((a,b)=>a-b)){const enc=sites(c,L,graph,key);same(enc,box[key],'individual reciprocal scale bounds');for(const w of expected)own.push({...calc(49,L,w.lo,w.hi,c,graph,enc).values,scaleDelta:key});}
    same(own,arch,'all site-specific physical powers');active=[...expected,...own];
   }
   effective=base.replace(record,'module.exports=injectStats(applyPhysical(module.exports,'+JSON.stringify({...tables,[L]:active})+'));');
   if(L===48||L===50){const a='.filter(w=>le(q(w.lo,1000),vmin)',b=".filter(w=>(!w.scaleDelta||le(deltaSq,q(w.scaleDelta,1000000000)))&&le(q(w.lo,1000),vmin)";if(effective.split(a).length!==2)throw Error('scale gate');effective=effective.replace(a,b);same(effective,read('compiled-'+L+'.js'),'site production binding');}

 } else {
   const moment=mod(read('moment-dp.js')), rowStats=mod(read('row-statistics.js'));
   for(const w of tables[L]){for(const [p,key,kind]of [[2,'a2','absolute'],[3,'a3','absolute'],[3,'s3','signed'],[4,'a4','absolute'],[5,'a5','absolute'],[6,'a6','absolute'],[7,'a7','absolute'],[8,'a8','absolute']])same(moment.capMoment(data,L,w.lo,w.hi,p,kind).unitsMillionths,w[key],'global '+key);
     const rays=[];for(let p=2;p<=8;p++){let v=-Infinity;for(let i=0;i<25;i++)v=Math.max(v,moment.capMoment(data,L,w.lo,w.hi,p,'absolute',i).unitsMillionths);rays.push(v);}same(rays,w.row,'absolute row inputs');
     const st=rowStats.rowStatistics(moment,data,L,w.lo,w.hi);for(const [k,v]of Object.entries(st))same(v,w[k],'row statistics '+k);gridCount++;}
 }
 const out=mod(read('direct-atlas.js')).directAtlas(rawRead,mod(read('cover-model.js')).coverModel,effective,L);
 same(out,json('atlas-'+L+'.json'),'complete bounded domain and all per-interval gains');
 let at=0,minimum=Infinity,leaves=0;for(const g of out.groups)for(const c of g.cells){if(c[0]!==at||c[1]<=c[0]||c[4]!== (BigInt(c[2])*100000n>BigInt(goal)))throw Error('strict interval comparator');at=c[1];if(c[4])minimum=Math.min(minimum,c[2]);leaves++;}
 if(at!==668213||minimum!==out.floor||leaves!==out.passed+out.failed)throw Error('frontier');
 return {n:49,L,goal,grids:gridCount,originalInputs:registry!==null,domain:[0,at],coarse:out.groups.length,passed:out.passed,failed:out.failed,minimumPassing:minimum,marginTrillionths:String(BigInt(minimum)*100000n-BigInt(goal)),remaining:out.range};
}
module.exports={verify};
if(require.main===module){const fs=require('node:fs'),p=require('node:path'),args=process.argv.slice(2),full=args.includes('--full-inputs'),Ls=args.filter(x=>x!=='--full-inputs').map(Number);for(const L of Ls.length?Ls:[46,48,50,52,54])console.log(JSON.stringify(verify(k=>fs.readFileSync(p.join(__dirname,k),'utf8'),L,full)));}
