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

function verify(packed, selected) {
 const file=k=>k in packed?packed[k]:string(ungzip(packed[k+'.gz.b64']));
 const json=k=>JSON.parse(file(k)),mod=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;};
 const same=(a,b,tag)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error('mismatched '+tag);};
 const api=mod(file('corrected-lattice.js')),runtime=mod(file('v8-runtime.js')).runtime,p=json('production-inputs.json');
 const orders=selected==null?[58,59,60]:[selected];if(orders.some(n=>![58,59,60].includes(n)))throw Error('order');
 p.sources['cutoff-61-medium.js']=api.repairTemplate(p.sources['cutoff-61-medium.js']);
 const E=runtime(p),pools=[...new Set(orders.map(n=>n===60?'60-60':'58-59'))];
 for(const pool of pools){const ns=pool.split('-').map(Number);E.call('prepare-lower',...ns);E.call('make-medium',...ns);}
 const range=E.get('range-kernels'),domain=json('expected-domain.json');
 same({raw:range.raw,schur:range.schur,profiles:range.profiles,up4:range.up4},domain.rangeKernels,'Schur and raw input');
 same(E.get('calibrate-58').verify(),domain.calibration,'independent calibration');E.call('run-static58');
 same(E.data['high-capacity-58.json'],domain.capacity,'capacity');same(E.data['high-cut-58.json'],domain.reflection,'reflection');
 same(E.call('extra-reflection-build'),domain.extra,'extra reflected lower');
 const expected=json('expected-groups.json'),small=json('expected-small.json'),norm=[],memo=new Map;
 function medium(pool,mode){const k=pool+'-'+mode;if(memo.has(k))return memo.get(k);
  let m;if(mode==='basic')m=E.get('medium-'+pool);else{let v={'medium-primitive-54.js':E.sources['medium-'+pool+'.js']};for(const j of ['signed-quintic.js','joint-exp-shift.js'])v=mod(file(j)).adapt(v);
   m=runtime({sources:{...E.sources,['medium-'+pool+'.js']:v['medium-primitive-54.js']},data:E.data}).get('medium-'+pool);}
  memo.set(k,m);return m;}
 for(const n of orders){E.call('small-exact-lattice',n,2,76);const low=E.logs.map(JSON.parse);
  same(low,small.find(v=>v.n===n).small,'small grid '+n);if(low.length!==38||low.some((v,i)=>v[0]!==n||v[1]!==2*i+2||v[2]<=0))throw Error('small cover');
  const list=[];for(const [a,b,mode] of api.sections(n)){const floor=E.get('interpolation-shape').verify(E.data['natural-profile/profile.json'],n,Math.ceil(1000*b/n**2));
   const r={mode,...api.verifyGroup(n,a,b,mode,k=>E.data[k],medium,floor)};same(r,expected[n].find(v=>v.low===a),'medium '+n+' '+a);list.push(...r.proven);}
  let cursor=78;for(const r of list){if(r.L!==cursor||r.K<r.L||(r.K-r.L)%2)throw Error('finite cover');cursor=r.K+2;}
  if(1000*cursor<(n===58?49:54)*n*n)throw Error('reflection handoff');
  norm.push({n,small:low.length,groups:list.length,latticeMin:Math.min(...list.map(v=>v.lower)),last:cursor-2});}
 return norm;
}
module.exports={verify,inflate:k=>string(ungzip(k))};
