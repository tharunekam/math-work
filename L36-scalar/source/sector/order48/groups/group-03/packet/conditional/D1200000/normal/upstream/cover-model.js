function coverModel(read,source,L){
 const mod=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;},input=k=>read('graph/kernel/inputs/'+k),core=mod(read('graph/kernel/shell49.js')).open(input),degree=JSON.parse(read('angular/degree49.json'));
 const curve=mod(read('curve.js')),angular=mod(read('angular49.js')),tight=mod(read('tighten.js')),marks=mod(read('moremarks.js')),cond=mod(read('graph/conditioned-direct.js'));
 const preliminary=marks.bind(tight.bind(curve.bind(angular.strengthen(core,degree)))),bound=mod(source),e=preliminary.eng;
 const c={...preliminary,eng:{...e,assemble(n,a,d){const k=e.assemble(n,a,d);function patch(v){const w={...v},text=bound.source(v['signed-finite-angular.js']),needle='if(k%2===1){const z=';if(text.split(needle).length!==2)throw Error('switch');w['signed-finite-angular.js']=text.replace(needle,'if(globalThis.keepEven49&&k%2===1){const z=');w['medium-primitive-54.js']=bound.medium(v['medium-primitive-54.js']);return w;}return {...k,std:patch(k.std),advanced:patch(k.advanced)};}}};
 function solver(s){s=curve.solver(s);const needle='  for(let j=1;j<v.breaks.length;j++){const a=Math.max(loRaw';if(s.split(needle).length!==2)throw Error('exact original solver');
 const use=`  {const grid=Array.from({length:281},(_,i)=>i/4),fineRaw=E.get('lattice-raw-price').pricesForVariance(n,L,grid),fineJoint=E.get('lattice-joint-price').pricesForVariance(n,L,grid);const entries=[];
   for(let i=1;i<v.breaks.length;i++){const x=Math.max(0,v.breaks[i-1]*10000),y=Math.min(v.maxVariance,v.breaks[i]*10000);if(y<=x)continue;const cuts=[];
    for(let j=1;j<fineRaw.breaks.length;j++){const a=Math.max(x,fineRaw.breaks[j-1]*10000),b=Math.min(y,fineRaw.breaks[j]*10000);if(a<b)cuts.push([a,b,Math.max(v.raw[i],fineRaw.raw[j]),Math.max(w.raw[i],fineJoint.raw[j])]);}
    if(!cuts.length||cuts[0][0]!==x||cuts.at(-1)[1]!==y||cuts.some((r,j)=>j&&cuts[j-1][1]!==r[0]))throw Error('fine partition');
    entries.push({row:[x,y,v.raw[i],w.raw[i]],cuts});}
   if(!entries.length||entries[0].row[0]!==0||entries.at(-1).row[1]!==v.maxVariance||entries.some((r,j)=>j&&entries[j-1].row[1]!==r.row[0]))throw Error('full variance domain');
   return {max:v.maxVariance,entries,eval:(args,flag=true)=>{globalThis.keepEven49=flag;return cell(...args);}};}\n`;return s.replace(needle,use+needle);}
 const get=k=>k==='../../conditioned-sources.json'?read('graph/conditioned-sources.json'):k==='prior/solver.js'?solver(input(k)):input(k),m=cond.run(c,get,L).one.M;
 return m.direct(L,0,true);}

module.exports={coverModel};
