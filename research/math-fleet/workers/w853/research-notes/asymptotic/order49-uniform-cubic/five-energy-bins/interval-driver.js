function pointModel(read,source,L){
 const mod=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;},input=k=>read('graph/kernel/inputs/'+k),core=mod(read('graph/kernel/shell49.js')).open(input),degree=JSON.parse(read('angular/degree49.json'));
 const curve=mod(read('curve.js')),angular=mod(read('angular49.js')),tight=mod(read('tighten.js')),marks=mod(read('moremarks.js')),cond=mod(read('graph/conditioned-direct.js'));
 const preliminary=marks.bind(tight.bind(curve.bind(angular.strengthen(core,degree)))),bound=mod(source),e=preliminary.eng;
 const c={...preliminary,eng:{...e,assemble(n,a,d){const k=e.assemble(n,a,d);function patch(v){const w={...v},text=bound.source(v['signed-finite-angular.js']),needle='if(k%2===1){const z=';if(text.split(needle).length!==2)throw Error('switch');w['signed-finite-angular.js']=text.replace(needle,'if(globalThis.keepEven49&&k%2===1){const z=');w['medium-primitive-54.js']=bound.medium(v['medium-primitive-54.js']);return w;}return {...k,std:patch(k.std),advanced:patch(k.advanced)};}}};
 function solver(s){s=curve.solver(s);const needle='  for(let j=1;j<v.breaks.length;j++){const a=Math.max(loRaw';if(s.split(needle).length!==2)throw Error('exact original solver');
 const use=`  {const [a,b]=globalThis.window49;const g=Array.from({length:281},(_,i)=>i/4),f=E.get('lattice-raw-price').pricesForVariance(n,L,g),h=E.get('lattice-joint-price').pricesForVariance(n,L,g);
 const i=v.breaks.findIndex((v0,j)=>j&&v0*10000>=b&&v.breaks[j-1]*10000<=a);const j=f.breaks.findIndex((v0,k)=>k&&v0*10000>=b&&f.breaks[k-1]*10000<=a);
 if(i<0||j<0||b>v.maxVariance)throw Error('bound outside fine or coarse cell '+a+' '+b);
 return cell(a,b,Math.max(v.raw[i],f.raw[j]),Math.max(w.raw[i],h.raw[j]));}\n`;return s.replace(needle,use+needle);}
 const get=k=>k==='../../conditioned-sources.json'?read('graph/conditioned-sources.json'):k==='prior/solver.js'?solver(input(k)):input(k),m=cond.run(c,get,L).one.M;
 return (a,b,flag)=>{globalThis.keepEven49=flag;globalThis.window49=[a,b];return m.direct(L,0,true);};}

module.exports={pointModel};
