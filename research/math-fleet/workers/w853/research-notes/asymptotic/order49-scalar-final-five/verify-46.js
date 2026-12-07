'use strict';
function verify46(env) {
 const {read,mod,json,same,c,graph,base,rawRead,cov,expected,registry,gridCount,goal}=env,L=46;
 const initial=mod(read('site-bounds.js')).sites,ref=mod(read('reflected-boxes.js')).reflectedBoxes,siteMoment=mod(read('site-moments.js')).priceGrid,conditionalMoment=mod(read('raw-conditioned-site-prices.js')).priceGrid;
 const boxes=json('site-calibration-46.json'),archive=json('site-moments-46.json'),physical=[],coordinates={};
 for(const D of Object.keys(boxes).map(Number).sort((a,b)=>a-b)){
   const original=initial(c,L,graph,D),fold=ref(c,L,graph,D,original);same({original,fold},boxes[D],'energy 46 physical site bounds');coordinates[D]=fold;
   for(const w of expected)physical.push({...siteMoment(49,L,w.lo,w.hi,c,graph,fold).values,scaleDelta:D});
 }
 same(physical,archive,'all unconditional site moment prices');
 const conditioned=[];
 for(const D of [1500000,2000000,2500000,3000000]){
   const path='conditional-46/D'+D+'/',settings=json(path+'settings.json'),{lo,hi,thresholds}=settings;
   if(settings.n!==49||settings.L!==L||settings.D!==D||lo!==900||hi!==1100||thresholds.some((g,i)=>!Number.isSafeInteger(g)||g<0||(i&&g<=thresholds[i-1])))throw Error('conditional parameters');
   same(coordinates[D],json(path+'coordinate-bounds.json'),'conditional geometry');
   const results=conditionalMoment(49,L,lo,hi,c,graph,thresholds.map(g=>[0,g]),coordinates[D]).values.map(w=>({...w,scaleDelta:D,cap:w.right}));
   same(results,json(path+'conditional-moments.json'),'raw-conditioned moment inputs');conditioned.push(...results);
 }
 const thresholds=[1700000,1775000,1825000,1875000,1925000,2000000];
 const atlas=mod(read('cover-capacity.js')).coverCapacity(rawRead,cov,base,L,[...expected,...physical],conditioned,thresholds,null);
 same(atlas,json('atlas-46.json'),'full two-parameter atlas');
 let frontier=0,success=0,minimum=Infinity;const strict=x=>BigInt(x)*100000n>BigInt(goal);
 for(const group of atlas.groups)for(const x of group.cells){
   if(x.v[0]!==frontier||x.v[1]<=frontier||x.base[0]!==x.v[0]||x.base[1]!==x.v[1]||x.base[4]!==strict(x.base[2]))throw Error('original bin');frontier=x.v[1];
   let lower=x.base[2];if(x.branches){let from=x.v[2];const lows=[];for(const [i,b]of x.branches.entries()){
     if(b.floor!==from||b.out[0]!==x.v[0]||b.out[1]!==x.v[1]||b.out[4]!==strict(b.out[2])||(b.cap===null)!==(i===x.branches.length-1)||(b.cap!==null&&b.cap<=from))throw Error('raw-gradient cover');
     from=b.cap;lows.push(b.out[2]);}if(from!==null)throw Error('unbounded upper case');lower=Math.max(lower,Math.min(...lows));}
   if(lower!==x.lower||x.ok!==strict(lower))throw Error('per-bin strict comparator');if(x.ok){success++;minimum=Math.min(minimum,lower);}
 }
 if(frontier!==668213||success!==atlas.passed||minimum!==atlas.minimum||atlas.groups.length!==16)throw Error('full raw/variance cover');
 return {n:49,L,goal,grids:gridCount,originalInputs:registry!==null,domain:[0,frontier],coarse:16,passed:success,failed:atlas.failed,minimumPassing:minimum,marginTrillionths:String(BigInt(minimum)*100000n-BigInt(goal)),remaining:atlas.remaining};
}module.exports={verify46};