'use strict';
function verify48(read, added, pending){
 const G=1193386972819n, seen=new Map;
 function assert(condition,message){if(!condition)throw Error(message)}
 function enter(L,kind,detail){assert(Number.isInteger(L)&&L>=2&&L<118&&L%2===0&&!seen.has(L),'non-disjoint energy '+L);seen.set(L,{energy:L,method:kind,...detail})}
 function cells(sequence){let previous=0,minimum=Infinity;for(const r of sequence){assert(r[0]===previous&&r[1]>r[0]&&r[4]===true&&Number.isSafeInteger(r[2])&&BigInt(r[2])*100000n>G,'spectral interval');previous=r[1];minimum=Math.min(minimum,r[2])}assert(previous===682089,'uncovered raw variance');return{intervals:sequence.length,minimumTenMillionths:minimum,marginTrillionths:String(BigInt(minimum)*100000n-G)}}
 function graph(L,dir){const c=read(dir+'/closure.json');assert(c.covered===true&&c.leaves>0&&Array.isArray(c.planes),'graph status');let total=0,min=null;for(const p of c.planes){const cost=BigInt(p[3]);assert(Number.isInteger(p[2])&&p[2]>0&&cost*256n*48n**2n>BigInt(L)*10n**9n,'graph block price');total+=p[2];if(min===null||cost<min)min=cost}assert(total===c.leaves&&String(min)===String(c.minimum),'graph total');return {terminalWords:total,referencePlanes:c.planes.length,minimumSignedScore:String(min)}}
 const h=read('core/baseline/high/high.json');assert(h.order===48&&BigInt(h.naturalUpper)===G,'natural target');let left=51;for(const s of h.shelves.shelves){assert(s.lo===left&&s.cap>s.lo&&BigInt(Math.round(1e7*s.adjustedLower))*100000n>G,'capacity interval');left=s.cap}assert(left===126,'high coverage');for(const s of [...h.capacity.shelves].sort((x,y)=>x.lo-y.lo)){assert(s.lo===left&&s.cap>s.lo,'high shelves');left=s.cap}assert(left===180&&h.reflection.n===48&&h.reflection.finalThreshold===414&&118000>=51*48**2&&414000<=180*48**2,'high join');
 for(const dir of ['low2to18','low20to24','energy26','direct96','direct100','direct106','direct112']){
  const rows=read('core/baseline/'+dir+'/expected.json');
  for(const [key,q]of Object.entries(rows)){const L=Number(key);assert(q.n===48&&q.L===L,'stock energy');let detail;
   if(q.method==='coarse'){assert(q.r.length>0&&q.r.every(x=>x[0]===48&&x[1]===L&&Number.isSafeInteger(x[2])&&x[2]>0),'coarse cut');detail={minimumSignedScore:Math.min(...q.r.map(x=>x[2]))}}
   else if(q.method==='direct'){assert(q.r.n===48&&q.r.L===L&&q.r.missing.length===0&&BigInt(q.r.goal)===G,'direct scope');detail=cells(q.r.cells);assert(detail.minimumTenMillionths===q.r.lower,'direct price')}
   else{assert(['primitive','conditioned'].includes(q.method)&&q.r.n===48&&q.r.L===L&&q.r.failures.length===0&&q.r.audit.length>0&&q.r.audit.every((x,i)=>x[0]===i+1&&x.at(-1)>0),'low scalar audit');detail={cuts:q.r.audit.length,minimumSignedScore:Math.min(...q.r.audit.map(x=>x.at(-1)))}}
   enter(L,q.method,detail);
  }
 }
 enter(28,'graph',graph(28,'core/baseline/energy28'));
 const d=read('core/baseline/energy94/ledger.json');assert(d.L===94&&d.n===48&&!d.missing.length&&BigInt(d.goal)===G,'94 scope');const pr=cells(d.cells);assert(pr.minimumTenMillionths===d.lower,'94 price');enter(94,'direct',pr);
 for(const [L,kind,dir]of added){
   if(kind==='graph')enter(L,kind,graph(L,dir));
   else if(kind==='spectral'){const s=read(dir+'/scope.json'),r=read(dir+'/ledger.json');assert(s.n===48&&s.L===L&&s.claimedWhole===true&&r.length===16&&r.every((a,i)=>a.i===i),'spectral scope');enter(L,kind,cells(r.flatMap(x=>x.cells)))}
   else throw Error('unknown additional method');
 }
 const unresolved=Array.from({length:58},(_,i)=>2*i+2).filter(L=>!seen.has(L));assert(JSON.stringify(unresolved)===JSON.stringify(pending),'unexpected open energies');
 const spectrum=read('spectrum.json').wholeSpectrumByToeplitzOrder[48];assert(spectrum.length>=59&&spectrum[0]==='1','energy spectrum');let total=1n;for(let i=2;i<=47;i++)total*=BigInt(i);
 const openWords=unresolved.reduce((z,L)=>z+BigInt(spectrum[L/2]),0n);
 return {n:48,identity:'1',energyUniverse:'positive even integers',finiteClasses:seen.size,highFrom:118,highReflectionFrom:414,unresolved,possibleWordsInUnresolvedEnergies:String(openWords),strictOutsideMissingEnergies:String(total-openWords-1n),universe:String(total),rows:[...seen.values()].sort((a,b)=>a.energy-b.energy)};
}
module.exports={verify48};
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),assert=require('node:assert/strict');
 const manifest=require('./manifest.json');
 function resolve(key){if(key==='spectrum.json')return path.resolve(__dirname,manifest.spectrum);const [top,...rest]=key.split('/');return path.resolve(__dirname,manifest.roots[top],...rest);}
 function read(key){const bytes=fs.readFileSync(resolve(key));const oid=crypto.createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');assert.equal(oid,manifest.blobs[key],key);return JSON.parse(bytes.toString('utf8'));}
 if(process.argv.includes('--full')){const cp=require('node:child_process');for(const [root,...args]of manifest.originalCommands){const cwd=path.resolve(__dirname,manifest.roots[root]);const r=cp.spawnSync(process.execPath,args,{cwd,stdio:'inherit'});if(r.error)throw r.error;if(r.status!==0)throw Error('original verifier failed in '+root);}}
 const r=verify48(read,manifest.additional,manifest.missing);assert.deepEqual(r,require('./expected.json'));console.log(JSON.stringify(r));
}
