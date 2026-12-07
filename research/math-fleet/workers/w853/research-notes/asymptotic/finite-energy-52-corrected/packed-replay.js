function base64Raw(s){const a='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/',d=new Int16Array(128).fill(-1);for(let i=0;i<a.length;i++)d[a.charCodeAt(i)]=i;const bytes=new Uint8Array(Math.ceil(s.length*.75));let k=0,buf=0,n=0;for(let i=0;i<s.length;i++){const t=d[s.charCodeAt(i)];if(t==null||t<0)continue;buf=buf*64+t;n+=6;if(n>=8){n-=8;bytes[k++]=(buf>>n)&255;buf&=(1<<n)-1;}}return bytes.subarray(0,k);}
function ungzip(s){
 const b=typeof s==='string'?base64Raw(s):s;if(b[0]!==31||b[1]!==139||b[2]!==8)throw Error('gzip header');
 const word=i=>(b[i]+b[i+1]*256+b[i+2]*65536+b[i+3]*16777216)>>>0;
 const size=word(b.length-4);if(size>128*1024*1024)throw Error('unreasonable gzip member');let out=new Uint8Array(size),p=0,k=10;const flags=b[3];if(flags&4){const n=b[k]|b[k+1]<<8;k+=2+n;}if(flags&8)while(b[k++]!==0){}if(flags&16)while(b[k++]!==0){}if(flags&2)k+=2;
 let at=k*8;function read(n){let x=0;for(let t=0;t<n;t++)x|=(b[at>>>3]>>((at++)&7)&1)<<t;return x;}
 function huffman(lens){const n=Int16Array.from({length:16},(_,i)=>lens.filter(v=>v===i).length);n[0]=0;const fc=new Int32Array(16),base=new Int32Array(16),symbols=[];for(let i=1;i<=15;i++){fc[i]=(fc[i-1]+n[i-1])*2;base[i]=symbols.length;lens.forEach((l,s)=>{if(l===i)symbols.push(s);});}return ()=>{let c=0;for(let i=1;i<=15;i++){c=c*2+read(1);if(c>=fc[i]&&c<fc[i]+n[i])return symbols[base[i]+c-fc[i]];}throw Error('Huffman code');};}
 const fixed=huffman(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8)),fd=huffman(Array(32).fill(5)),len=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],dist=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 let final=0;while(!final){final=read(1);const kind=read(2);if(!kind){at=(at+7)&~7;const n=read(16);if((n^read(16))!==65535)throw Error('stored block');for(let i=0;i<n;i++)out[p++]=read(8);continue;}
 let lit=fixed,ds=fd;if(kind===2){const hn=257+read(5),dn=1+read(5),cn=4+read(4),order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],ll=Array(19).fill(0);for(let i=0;i<cn;i++)ll[order[i]]=read(3);const dec=huffman(ll),lengths=[];while(lengths.length<hn+dn){const x=dec();if(x<16)lengths.push(x);else{const n=x===16?3+read(2):x===17?3+read(3):11+read(7),v=x===16?lengths.at(-1):0;if(v==null)throw Error('repeat code');for(let k=0;k<n;k++)lengths.push(v);}}if(lengths.length!==hn+dn)throw Error('length repeat');lit=huffman(lengths.slice(0,hn));ds=huffman(lengths.slice(hn));}else if(kind!==1)throw Error('invalid deflate block');
 for(;;){const sym=lit();if(sym<256){out[p++]=sym;continue;}if(sym===256)break;const k=sym-257,len0=len[k]+read(le[k]),dd=ds(),d=dist[dd]+read(de[dd]);if(d>p||p+len0>size)throw Error('gzip distance');for(let i=0;i<len0;i++){out[p]=out[p-d];p++;}}
 }
 if(p!==size)throw Error('gzip size');const tab=new Uint32Array(256);for(let i=0;i<256;i++){let c=i;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0);tab[i]=c>>>0;}let crc=-1;for(const x of out)crc=(crc>>>8)^tab[(crc^x)&255];if(((crc^-1)>>>0)!==word(b.length-8))throw Error('gzip CRC');return out;
}
function string(b){let s='';for(let i=0;i<b.length;){const a=b[i++];if(a<128){s+=String.fromCharCode(a);continue;}let c;if(a<224)c=(a&31)*64+(b[i++]&63);else if(a<240)c=(a&15)*4096+64*(b[i++]&63)+(b[i++]&63);else c=(a&7)*262144+4096*(b[i++]&63)+64*(b[i++]&63)+(b[i++]&63);s+=String.fromCodePoint(c);}return s;}

function verify(packed, options={}) {
 const file=k=>k in packed?packed[k]:string(ungzip(packed[k+'.gz.b64']));
 const json=k=>JSON.parse(file(k)),mod=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;};
 const same=(a,b,tag)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error('comparison failed '+tag);};
 const P=json('source-and-inputs.json'),gram=json('primitive-gram.json'),code=file('comparison-runtime.js'),runtime=mod(code).runtime;
 const source=mod(file('repaired-kernels.js')).repair(P.sources).sources;
 const rowNames=['joint-exp-shift.js','binding-small-moments51.js','signed-quintic51.js'];
 const bindings=Object.fromEntries(rowNames.map(k=>[k,file(k)]));
 const rowSource=mod(file('bind-rows.js')).bind(source,bindings,bindings['binding-small-moments51.js'],bindings['signed-quintic51.js'],file('higher-row-moments.js'),file('early-second-moment.js'));
 const withProjection=s=>mod(file('bind-even-reflection.js')).bindReflect(s,file('reflected-cell51.js'));
 const lowPrograms={};for(const edge of [false,true]){
  let local=code.replace('if(local.failures.length){','if(false){');
  if(edge)local=local.replaceAll("'past-assignment'","'edge-assignment'").replaceAll("'past-assignment65'","'edge-assignment65'");
  lowPrograms[edge]=mod(local).local52;
 }
 const chosen=options.energies||Array.from({length:73},(_,i)=>2+2*i);
 if(chosen.some(v=>!Number.isSafeInteger(v)||v<2||v>146||v%2))throw Error('order-52 energy outside verified domain');
 const old=json('old-small-boxes.json'),historical=json('historical-graphs.json').enumerated;
 const expectedCuts=json('expected-new-cuts.json'),direct=json('expected-direct.json'),U=json('row-inputs.json');
 const moment=json('small-moment-prices.json'),lags=json('reflected-lags.json'),shape=mod(file('interpolation-shape.js')),profile=json('profile.json');
 if(options.fullInputs!==false){
  const fresh=mod(file('row-prices.js')).buildPrices(runtime,P,U,mod(file('calibrate-scale.js')));same(fresh,moment,'27,048 signed/row objective entries');
  const pr='research-notes/asymptotic/', extra={...U.sources,...P.sources};
  extra[pr+'energy-costs-capacity.js']=P.sources['energy-costs-capacity.js'];extra[pr+'weighted-orphan-cut.js']=file('weighted-orphan-cut.js');extra['derive-reflected-lags.js']=file('derive-reflected-lags.js');
  same(runtime({sources:extra,data:P.data}).call('derive-reflected-lags',120),lags,'reflected exact DAG');
  same(runtime(P).get('primitive-gram53').gram(52),gram,'primitive Gram');
 }
 const receipts=[];
 const below=chosen.filter(v=>v<=36);if(below.length){
  const got=runtime(P).call('coarse-small-panel',52,Math.min(...below),Math.max(...below));
  const saved=json('coarse-small.json');for(const L of below){const r=got.find(t=>t[1]===L);same(r,saved.find(t=>t[1]===L),'coarse '+L);if(!(r[2]>0))throw Error('coarse margin');receipts.push([L,'coarse',r[2]]);}
 }
 for(const L of chosen.filter(e=>e>=38&&e<=82)){
  const r=old.find(r=>r.L===L),edge=56<=L&&L<=66,local=lowPrograms[edge](P,gram,L,r.mode);
  same(local.local,r.local,'priced local '+L);same(local.price,r.price,'Gram and projections '+L);
  if(!r.local.failures.length){receipts.push([L,'local',Math.min(...r.local.audit.map(v=>v[5]))]);continue;}
  const E=runtime({sources:rowSource,data:{...P.data,'small-moment-rows51.json':moment}}),site=shape.verify(profile,52,Math.ceil(1000*L/2704));
  E.data['inputs-58-60.json'].mediumShape=site;E.data['priced-local-'+L+'.json']=local.local;E.data['primitive-price-'+L+'.json']=local.price;
  const next=E.call('threshold-grid',L),oldCuts=r.cuts.filter(t=>!t[6]),active=next.filter(t=>!t[6]);
  const w=active.map(([a,b,g,h,x,y])=>oldCuts.findIndex(([c,d,i,j,f,z])=>a>=c&&b<=d&&g<=i&&h<=j&&x<=f&&y<=z));
  same({cuts:next,w,z:site},expectedCuts[L],'conditional prices and covered boxes '+L);
  if(w.some(v=>v<0))throw Error('uncovered '+L);
  if(active.length){
   const hist=historical.find(r=>r.L===L),oldProof=r.earlierTerminal;
   if(!hist||!oldProof||hist.leaves!==oldProof.seen||oldProof.unproved!==0||hist.streamSha256.length!==64||hist.logLowerUnits!==oldProof.positiveLogFloor||256n*2704n*BigInt(hist.logLowerUnits)<=BigInt(L)*10000000n)throw Error('historical graph scope '+L);
  }
  receipts.push([L,'boxes',active.length]);
 }
 for(const L of chosen.filter(e=>e>=84)){
  const template=L<=96?rowSource:source,compiled=L<=120?withProjection(template):template;
  const E=runtime({sources:compiled,data:{...P.data,'small-moment-rows51.json':moment,'reflected-lags.json':lags}});
  E.data['inputs-58-60.json'].mediumShape=shape.verify(profile,52,L<=120?Math.ceil(1000*L/2704):55);
  E.data['probe.json']={n:52,L,failures:[{rawMinimum:0}]};
  if(L<=136)E.data['primitive-price-'+L+'.json']=E.get(L<=108?'past-assignment':'primitive-assignment').table(52,L,gram);
  const out=E.call(L<=136?'direct-primitive-54':'energy-reflected-direct','probe.json',L<=120?'fine':'coarse');
  same(out,direct[L],'direct '+L);
  if(out.N!==52||out.L!==L||!out.joined||out.upper!==1193186062639||out.unit!==10000000)throw Error('direct identity '+L);
  let end=0;for(const [a,b,v,,ok] of out.cells){if(a!==end||b<=a||!ok||BigInt(v)*100000n<=1193186062639n)throw Error('failed direct bin');end=b;}
  if(end!==629776)throw Error('short variance range');receipts.push([L,'direct',Math.min(...out.cells.map(v=>v[2]))]);
 }
 const cont=json('expected-continuation.json');same(cont.reflection.interval,['.054','.126'],'continuation starts');if(cont.capacity.staticFrom!=='.126'||148000<54*52*52)throw Error('high handoff');
 if(!options.energies)same(receipts.map(v=>v[0]),chosen,'73 even bands');
 return receipts;
}
module.exports={verify,inflate:s=>string(ungzip(s))};
