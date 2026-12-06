import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {coordinates,originalSigns} from '../../conditional-39/native-host-check/marked-635162/project-eight-bare-exteriors.mjs';

// Verifies all physical positive inferences independently of seed enumeration.
// A successful bounded sweep without an implication is recorded as unclassified.
export function verifyGluing(c,caseRow){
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
  return {d:r.d,t:r.t,terminal:alreadyImpossible||clash||Boolean(r.secondary_overflow_seed),implied};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const paths=process.argv.slice(2);if(!paths.length)throw Error('Expected one or more short-gluing block JSON files');
 const A=coordinates(),native=originalSigns(JSON.parse(readFileSync(new URL('../../conditional-39/signed-input-39.json',import.meta.url))).catalogue,A),seen=new Set(),positive=[];
 for(const p of paths){const b=JSON.parse(readFileSync(p));if(b.hi-b.lo!==b.cases.length)throw Error('Wrong range size');for(const row of b.cases){if(seen.has(row.d))throw Error('Repeated direction');seen.add(row.d);const v=verifyGluing({A,native},row);if(v.terminal||v.implied.length)positive.push(v);}}
 console.log(JSON.stringify({checked:seen.size,positive}));
}
