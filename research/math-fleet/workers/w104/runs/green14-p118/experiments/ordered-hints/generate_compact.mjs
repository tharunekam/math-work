/** Regenerate selected compact certificates from the originally extracted W04 states. */
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

function makeInstance(id,redWords,availWords) {
const bits = words=>words.reduce((x,y,i)=>x+(BigInt(y)<<(64n*BigInt(i))),0n);
const cap=(1n<<218n)-1n, red=bits(redWords), avail=bits(availWords), free=avail&~red;
const variables=Array.from({length:218},(_,i)=>i).filter(i=>free>>BigInt(i)&1n);
const positives=[], negatives=[];
for(let d=1;14*d<218;d++)for(let a=0;a+14*d<218;a++){let b=0n;for(let t=0;t<15;t++)b|=1n<<BigInt(a+t*d);if(!(b&red))positives.push({mask:b&free,a,d});}
for(let d=1;2*d<218;d++)for(let a=0;a+2*d<218;a++){const b=(1n<<BigInt(a))|(1n<<BigInt(a+d))|(1n<<BigInt(a+2*d));if(!(b&(cap^avail)))negatives.push({mask:b&free,a,d});}
function subsume(rows){const hist=new Map();for(const r of rows)if(!hist.has(r.mask))hist.set(r.mask,r);const result=[...hist.values()];return result.filter((r,i)=>!result.some((s,j)=>j!==i && (s.mask&r.mask)===s.mask));}
return {id,red,avail,free,variables,positives:subsume(positives),negatives:subsume(negatives),raw:[positives.length,negatives.length]};
}

function cdcl(p,opts={}) {
const refs=p.variables;const initial=[...p.positives.map(c=>[c,1]),...p.negatives.map(c=>[c,-1])];
const cls=initial.map(([c,s])=>refs.filter(x=>(c.mask>>BigInt(x))&1n).map(x=>s*(x+1)));
const base=cls.length, value=new Int8Array(219), level=new Int16Array(219), why=new Int32Array(219);why.fill(-1);
const trail=[],bounds=[],score=new Float64Array(219);let conf=0,dec=0,inc=1;
const assign=(lit,reason)=>{const a=Math.abs(lit);value[a]=Math.sign(lit);why[a]=reason;level[a]=bounds.length;trail.push(lit)};
const sign=l=>l>0?1:-1;
while(conf<(opts.max||2000)){
 let conflict=-1,best=null, scoreCur=new Int32Array(219);
 for(;;){
  let changed=false;best=null;scoreCur.fill(0);
  for(let j=0;j<cls.length;j++){
   const c=cls[j];let count=0,last=0,ok=false;
   for(const l of c){const v=value[Math.abs(l)];if(v===sign(l)){ok=true;break}if(!v){last=l;count++;}}
   if(ok)continue;
   if(!count){conflict=j;break;}
   if(count===1){assign(last,j);changed=true;continue;}
   if(c[0]>0&&(!best||count<best[0]))best=[count,c];
   if(count<=6){let w=(1<<(6-count));for(const l of c)if(!value[Math.abs(l)])scoreCur[Math.abs(l)]+=w;}
  }
  if(conflict>=0||!changed)break;
 }
 if(conflict>=0){
  conf++;
  if(!bounds.length)return {decisions:dec,conflicts:conf,learned:[...cls.slice(base),[]]};
  const out=new Set(cls[conflict]);let t=trail.length-1;
  const depth=bounds.length;
  for(;;){
   let cnt=0;for(const x of out)if(level[Math.abs(x)]===depth)cnt++;
   if(cnt<=1)break;
   while(t>=0&&!out.has(-trail[t]))t--;
   if(t<0)throw Error('invalid analysis trail');
   const a=trail[t--],rs=why[Math.abs(a)];if(rs<0)throw Error('decision as reason');
   out.delete(-a);for(const x of cls[rs])if(x!==a)out.add(x);
  }
  const c=[...out].sort((a,b)=>level[Math.abs(b)]-level[Math.abs(a)]||a-b);
  if(!c.length)return {decisions:dec,conflicts:conf,learned:[...cls.slice(base),[]]};
  if(level[Math.abs(c[0])]!==depth)throw Error('missing asserting literal');
  const back=c.length===1?0:level[Math.abs(c[1])];
  const cutoff=bounds[back];while(trail.length>cutoff){const a=Math.abs(trail.pop());value[a]=0;level[a]=0;why[a]=-1;}bounds.length=back;
  for(const x of c)score[Math.abs(x)]+=inc;inc*=opts.decay||1.035;
  if(inc>1e25){for(let i=0;i<219;i++)score[i]*=1e-25;inc*=1e-25;}
  cls.push(c);continue;
 }
 if(!best)throw Error('SAT');
 const cand=opts.all?refs.map(x=>x+1).filter(x=>!value[x]):best[1].map(Math.abs).filter(x=>!value[x]);
 let b=-1,bv=-1;
 for(const x of cand){const f=(opts.mix??0.07)*scoreCur[x]+score[x]/inc+(0.00001*((x*31+(opts.seed||1)*17)%47));if(f>bv){bv=f;b=x;}}
 if(b<0)throw Error('no pivot');bounds.push(trail.length);assign(opts.neg?-b:b,-1);dec++;
}
return {exhausted:true,conflicts:conf};
}

function verifyRUP(p,source,options={}) {
 const [pos,neg]=[p.positives,p.negatives]; const width=218;
 const clauses=[...pos.map(c=>[c,1]),...neg.map(c=>[c,-1])].map(([c,s])=>p.variables.filter(i=>((c.mask>>BigInt(i))&1n)!==0n).map(i=>s*(i+1)));
 const base=clauses.length;
 const parents=[],kept=[],priority=[],hints=[];
 for(let i=0;i<base;i++)priority.push(i);
 if(options.short)priority.sort((a,b)=>clauses[a].length-clauses[b].length);
 for(let ci=0;ci<source.length;ci++){
   const check=source[ci],v=new Int8Array(width+1),why=new Int32Array(width+1);why.fill(-1);
   if(check.some(x=>v[Math.abs(x)]))throw Error('noncanonical duplicate');
   for(const lit of check){if(!Number.isInteger(lit)||!lit||Math.abs(lit)>width)throw Error('invalid literal');v[Math.abs(lit)]=-Math.sign(lit);}
   let found=-1; const assignmentOrder=[];
   for(;;){
     let changed=false;
     for(const id of priority){
       const clause=clauses[id]; let free=0,last=0, sat=false;
       for(const lit of clause){const x=v[Math.abs(lit)];if(x===Math.sign(lit)){sat=true;break;}if(!x){free++;last=lit;}}
       if(sat)continue;
       if(!free){found=id;break;}
       if(free===1){v[Math.abs(last)]=Math.sign(last);why[Math.abs(last)]=id;assignmentOrder.push(id);changed=true;}
     }
     if(found>=0||!changed)break;
   }
   if(found<0){if(!options.filter)throw Error('clause '+ci+' not RUP');continue;}
   const deps=new Set();
   function trace(id){if(deps.has(id))return;deps.add(id);for(const lit of clauses[id])if(v[Math.abs(lit)]!==Math.sign(lit)){const prev=why[Math.abs(lit)];if(prev>=0)trace(prev);}}trace(found);
   const next=clauses.length;const d=[...deps].filter(k=>k>=base).map(k=>k-base);
   hints.push([...assignmentOrder.filter(x=>deps.has(x)),found]);parents.push(d);kept.push(ci);clauses.push(check);
   if(options.newFirst)priority.unshift(next);else priority.push(next);
 }
 const last=clauses.length-1;if(last<base||clauses[last].length)return {ok:false,kept};
 const uses=new Set();function go(i){if(uses.has(i))return;uses.add(i);for(const j of parents[i])go(j);}go(last-base);
 const scope=[...uses].sort((a,b)=>a-b).map(i=>kept[i]);
 return {ok:true,indices:scope,learned:scope.map(i=>source[i]),all_kept:kept.length,hints,base,clauses};
}

function checkOrderedHints(cert) {
 const board=218, bits=words=>words.reduce((a,w,i)=>a|(BigInt(w)<<(64n*BigInt(i))),0n);
 const red=bits(cert.source.red), available=bits(cert.source.avail), clauses=[];
 if((red & ~available)!==0n || available>>218n)throw Error('out of board');
 for (const [a,d,sign] of cert.original){
   const length=sign===1?15:sign===-1?3:0;
   if(!length||!Number.isSafeInteger(a)||!Number.isSafeInteger(d)||a<0||d<=0||a+(length-1)*d>=board)throw Error('invalid progression');
   const C=[];
   for(let j=0;j<length;j++){
     const x=a+j*d, pinRed=Boolean((red>>BigInt(x))&1n), pinBlue=!Boolean((available>>BigInt(x))&1n);
     if(sign===1 && pinRed || sign===-1 && pinBlue)throw Error('already satisfied base clause');
     if(!pinRed&&!pinBlue)C.push(sign*(x+1));
   }
   clauses.push(C);
 }
 for(const [claim,hints] of cert.lemmas){
   const v=new Int8Array(board+1);
   for(const l of claim){if(!Number.isInteger(l)||!l||Math.abs(l)>board||v[Math.abs(l)])throw Error('bad claimed literal');v[Math.abs(l)]=-Math.sign(l);}
   if(!hints.length)throw Error('empty hint list');
   hints.forEach((h,j)=>{
     if(!Number.isSafeInteger(h)||h<0||h>=clauses.length)throw Error('forward reference');
     const c=clauses[h];const open=c.filter(l=>!v[Math.abs(l)]);
     if(c.some(l=>v[Math.abs(l)]===Math.sign(l)))throw Error('satisfied hint');
     if(j===hints.length-1){if(open.length)throw Error('no final contradiction');}
     else {if(open.length!==1)throw Error('not unit');const l=open[0];v[Math.abs(l)]=Math.sign(l);}
   });
   clauses.push(claim);
 }
 if(cert.lemmas.length===0||cert.lemmas.at(-1)[0].length)throw Error('no final empty clause');
 return {accepted:true,original_clauses:cert.original.length,learned_clauses:cert.lemmas.length,
 unit_hints:cert.lemmas.reduce((n,p)=>n+p[1].length-1,0),conflict_hints:cert.lemmas.length};
}

function leanRup(cert,path) {
 const {id}=cert.source;
 const B=words=>words.reduce((a,w,k)=>a|(BigInt(w)<<(64n*BigInt(k))),0n);
 const knownR=B(cert.source.red),avail=B(cert.source.avail);
 const ps=[[118,true],[217,true],...Array.from({length:10},(_,i)=>[108+i,false]),...path];
 const pin=new Map(ps);for(let x=0;x<218;x++)if(Boolean(knownR>>BigInt(x)&1n)!==(pin.get(x)===true))throw Error('raw red mismatch');
 const blueTriples=[];
 for(let x=0;x<218;x++)if(!((avail>>BigInt(x))&1n)&&!pin.has(x)){
   let pick=null;
   for(let d=1;d<=108&&!pick;d++)for(let j=0;j<3;j++){
    const a=x-j*d;if(a<0||a+2*d>=218)continue;
    const xs=[a,a+d,a+d+d];if(xs.every(k=>k===x||pin.get(k)===true)){pick=[a,d,-1];break;}
   }
   if(!pick)throw Error('unsupported extra blue at '+x);
   blueTriples.push(pick);
 }
 const base=[];
 for(const [a,d,sign] of cert.original){const ls=[];for(let j=0;j<(sign===1?15:3);j++){
    const x=a+j*d;if(!((knownR>>BigInt(x))&1n)&&((avail>>BigInt(x))&1n))ls.push(sign*(x+1));}
   base.push(ls);
 }
 const rows=rs=>'['+rs.map(([a,d,s])=>512*d+2*a+(s>0?1:0)).join(',')+'].map decodeRow';
 const literal=x=>2*(Math.abs(x)-1)+(x>0?1:0);
 const packed=(w,vs)=>'0x'+vs.reduceRight((a,b)=>(a<<BigInt(w))|BigInt(b),0n).toString(16);
 const entries=[];
 for(const [lits,hints] of cert.lemmas){
   const vals=new Map(lits.map(l=>[Math.abs(l),l<0]));const words=[];
   for(const idx of hints.slice(0,-1)){
    const old=base[idx];if(old.some(l=>vals.get(Math.abs(l))===(l>0)))throw Error('satisfied');
    const rem=old.filter(l=>!vals.has(Math.abs(l)));if(rem.length!==1)throw Error('no unit');
    const l=rem[0];vals.set(Math.abs(l),l>0);const word=idx*512+literal(l);
    if(word>=2**24)throw Error('overflow');words.push(word);
   }
   const con=hints.at(-1);if(base[con].some(l=>vals.get(Math.abs(l))!==(l<0)))throw Error('bad conflict');
   entries.push('entry '+lits.length+' '+packed(9,lits.map(literal))+' '+words.length+' '+packed(24,words)+' '+con);base.push(lits);
 }
 const code='import ExtendedRUP\nnamespace Green14Unit.Case'+id+'\nopen Green14Packed.Sweep.Iteration\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\ndef pins : List (Fin 218 × Bool) := ['+ps.map(([a,b])=>'('+a+','+b+')').join(',')+']\ndef derived : List Row := '+rows(blueTriples)+'\ndef original : List Row := '+rows(cert.original)+'\ndef steps : List Entry := [\n  '+entries.join(',\n  ')+']\ntheorem completed : SolvedPins pins := extended_solves pins derived original steps (by decide +kernel)\n#print axioms completed\nend Green14Unit.Case'+id+'\n';
 return {code,id,rawPins:ps.length,extraBlueByRawTriple:blueTriples.length,original:cert.original.length,entries:entries.length};
}

const [statesFile,pathsFile,outputDir,...numbers]=process.argv.slice(2);
if(!statesFile || !pathsFile || !outputDir || !numbers.length)
  throw Error('usage: node generate_compact.mjs states.txt paths.json output-dir case ...');
const rows=new Map(fs.readFileSync(statesFile,'utf8').trim().split(/\r?\n/).map(s=>{
 const xs=s.trim().split(/\s+/);return [Number(xs[0]),xs];
}));
const paths=JSON.parse(fs.readFileSync(pathsFile,'utf8'));
fs.mkdirSync(outputDir,{recursive:true});
for(const key of numbers){
 const id=Number(key),row=rows.get(id);
 if(!row || !paths[key])throw Error('unknown original '+key);
 const geometry=makeInstance(id,row.slice(1,5),row.slice(5));
 const options={neg:true,all:true,mix:0.003,max:id===1146?2000:1800};
 const model=cdcl(geometry,options);
 if(model.exhausted)throw Error('selected search limit exceeded for '+key);
 let kept=verifyRUP(geometry,model.learned,{}).learned;
 if(id===1146){
  kept=verifyRUP(geometry,kept,{short:true}).learned;
  kept=verifyRUP(geometry,kept,{short:false}).learned;
  kept=verifyRUP(geometry,kept,{short:true}).learned;
 }
 const checks=verifyRUP(geometry,kept,{short:true});
 const originalIndices=[...new Set(checks.hints.flat().filter(k=>k<checks.base))].sort((a,b)=>a-b);
 const translate=new Map(originalIndices.map((x,i)=>[x,i]));
 const originals=[...geometry.positives.map(c=>[c.a,c.d,1]),...geometry.negatives.map(c=>[c.a,c.d,-1])];
 const cert={source:{id,red:row.slice(1,5),avail:row.slice(5)},
   original:originalIndices.map(x=>originals[x]),
   lemmas:kept.map((cl,i)=>[cl,checks.hints[i].map(h=>h<checks.base?translate.get(h):originalIndices.length+h-checks.base)])};
 const receipt=checkOrderedHints(cert);
 const result=leanRup(cert,paths[key]);
 fs.writeFileSync(path.join(outputDir,'RawRUP'+id+'.lean'),result.code);
 const digest=crypto.createHash('sha256').update(result.code).digest('hex');
 console.log(JSON.stringify({id,...receipt,bytes:Buffer.byteLength(result.code),sha256:digest}));
}
