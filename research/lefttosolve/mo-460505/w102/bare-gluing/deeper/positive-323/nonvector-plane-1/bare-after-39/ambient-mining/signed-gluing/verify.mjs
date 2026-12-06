import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {resolve,dirname} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {coordinates,originalSigns} from '../../../conditional-39/native-host-check/marked-635162/project-eight-bare-exteriors.mjs';

const here=dirname(fileURLToPath(import.meta.url));
const read=p=>JSON.parse(readFileSync(resolve(here,p),'utf8'));
function digest(bytes){return createHash('sha256').update(bytes).digest('hex');}
export function loadInputs(){
  const input=read('input-636156.json'),base=read('../absolute-signed-636101.json'),
    supplement=read('../../../../../template-bank/joint-independent/global-cap/native-36-after-short-256.json');
  const negative=inflateSync(Buffer.from(base.bitmask_zlib_base64,'base64'));
  const delta=inflateSync(Buffer.from(supplement.absolute_increment_zlib_base64,'base64'));
  if(negative.length!==597872 || delta.length!==negative.length || digest(negative)!==base.bitmask_sha256 ||
     digest(delta)!==supplement.absolute_increment_sha256) throw Error('signed bitmap identity');
  for(let i=0;i<negative.length;i++) negative[i]|=delta[i];
  if(digest(negative)!==input.mask_sha256 || digest(JSON.stringify(input.codes))!==input.domain_sha256 ||
    input.codes.length!==4615 || input.codes.some((v,i)=>v%2187===0 || i&&v<=input.codes[i-1] || (negative[v>>3]>>(v&7)&1))) throw Error('invalid enumerated domain');
  const A=coordinates(),native=originalSigns(read('../../../conditional-39/signed-input-39.json').catalogue,A);
  if(native.size!==109) throw Error('bare signed pencil changed');
  return {A,native,negative,input};
}

// Every accepted fragment or signed implication below is checked independently using physical points.
export function verifyNegativeGluing(c,caseRow,negative){
  const {A,native}=c,D=new Map(native),N=2187;
  function assign(d,t){
    for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]]){
      if(D.has(e)&&D.get(e)!==t)return false;
    }
    for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])D.set(e,t);
    return true;
  }
  function same(a,b){
    return a.size===b.size&&[...a].every(x=>b.has(x));
  }
  function close(seed){
    const pts=seed.slice(),s=new Set(pts);
    for(let i=1;i<pts.length&&pts.length<28;i++)for(let j=0;j<i&&pts.length<28;j++){
      const x=pts[i],y=pts[j],t=D.get(A.axis(x,y));
      if(t===undefined)continue;
      const z=A.minus(t,A.plus(x,y));
      if(!s.has(z)){
        s.add(z);
        pts.push(z);
      }
    }
    return s;
  }
  const r=caseRow;
  if(!assign(r.d,r.t))throw Error('Inconsistent input');
  if(r.end){
    if(r.end!=='primitive-overflow'||close(r.seed).size!==28)throw Error('Bad unary overflow');
    return {d:r.d,t:r.t,terminal:true,implied:[]};
  }
  const pieces=new Map();
  for(const [id,f]of Object.entries(r.shapes)){
    const hull=close(f.seed);
    if(hull.size<4||!same(hull,new Set(f.points)))throw Error('Incorrect signed fragment');
    pieces.set(Number(id),f.points);
  }
  const at=(k,s)=>{
    if(!pieces.has(k))throw Error('Unknown fragment');
    return new Set(pieces.get(k).map(x=>A.plus(x,s)));
  };
  let alreadyImpossible=false;
  const implied=[];
  for(const f of r.forced){
    const [x,y]=f.source.map(args=>at(...args)),pts=new Set([...x,...y]),ss=[...x].filter(p=>y.has(p));
    if(!f.triple.every(p=>ss.includes(p))||new Set(f.triple).size!==3)throw Error('Wrong proposed common points');
    for(const q of f.proof.steps){
      if(q.join){
        const [a,b,d,t,z]=q.join;
        if(a===b||!pts.has(a)||!pts.has(b)||pts.has(z)||A.axis(a,b)!==d||D.get(d)!==t||A.minus(t,A.plus(a,b))!==z)throw Error('False joint closure');
        pts.add(z);
      }else{
        const v=at(q.fragment,q.shift),w=q.shared;
        if(w.length===4){
          if(new Set(w).size!==4||!w.every(p=>pts.has(p)&&v.has(p)))throw Error('Bad four-point glue');
        }else if(w.length===5){
          const [a,b,z,d,t]=w;
          if(new Set([a,b,z]).size!==3||![a,b,z].every(x=>v.has(x)&&pts.has(x))||A.axis(a,b)!==d||D.get(d)!==t||A.minus(t,A.plus(a,b))===z)throw Error('Bad noncollinear glue');
        }else if(w.length===3&&q.forbidden?.length===2){
          const [a,b,z]=w,[d,tot]=q.forbidden,code=d*N+tot;
          if(new Set(w).size!==3||!w.every(x=>v.has(x)&&pts.has(x))||![A.axis(a,b),A.axis(b,z),A.axis(z,a)].includes(d)||A.plus(a,A.plus(b,z))!==tot||!(negative[code>>3]>>(code&7)&1))throw Error('Bad forbidden-line glue');
        }else throw Error('Bad gluing evidence');
        for(const p of v)pts.add(p);
      }
    }
    if(pts.size<28||!f.proof.points.every(p=>pts.has(p)))throw Error('The two planes are not proved distinct');
    if(ss.length>3)alreadyImpossible=true;
    const [a,b,z]=f.triple,t=A.plus(a,A.plus(b,z));
    if(t!==f.total)throw Error('Wrong signed sum');
    const e=Math.min(A.axis(a,b),A.axis(b,z),A.axis(z,a));
    implied.push(e*N+t);
  }
  let clash=false;
  for(const code of implied)if(!assign(code/N|0,code%N))clash=true;
  if(Boolean(r.clash)!==clash)throw Error('Reported signed clash mismatch');
  if(r.secondary_overflow_seed&&close(r.secondary_overflow_seed).size!==28)throw Error('Invalid ensuing hull');
  const forbidden=implied.filter(code=>{
    const d=code/N|0,t=code%N;
    return [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]].some(e=>{
      const k=e*N+t;
      return negative[k>>3]>>(k&7)&1;
    });
  });
  return {d:r.d,t:r.t,terminal:alreadyImpossible||clash||Boolean(r.secondary_overflow_seed)||forbidden.length>0,forbidden,implied};
}


export function replay(packet,c) {
  if(packet.domain_sha256!==c.input.domain_sha256 || packet.mask_sha256!==c.input.mask_sha256 ||
     !Number.isInteger(packet.lo)||!Number.isInteger(packet.hi)||packet.lo<0||packet.hi>4615||packet.lo>=packet.hi ||
     packet.cases.length!==packet.hi-packet.lo) throw Error('invalid exact case interval');
  const positive=[];
  for(const [j,row] of packet.cases.entries()){
    const code=c.input.codes[packet.lo+j],g=row.geometry;
    if(row.index!==j+packet.lo || row.code!==code || g.d*2187+g.t!==code) throw Error('incorrect physical hypothesis');
    const v=verifyNegativeGluing(c,g,c.negative);
    if(JSON.stringify(v)!==JSON.stringify(row.audit)) throw Error('consequence replay mismatch');
    if(v.terminal||v.implied.length) positive.push({index:row.index,code,terminal:v.terminal,implied:v.implied});
  }
  return positive;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href) {
  const p=JSON.parse(readFileSync(process.argv[2],'utf8')),positive=replay(p,loadInputs());
  console.log(JSON.stringify({lo:p.lo,hi:p.hi,certified:positive}));
}
