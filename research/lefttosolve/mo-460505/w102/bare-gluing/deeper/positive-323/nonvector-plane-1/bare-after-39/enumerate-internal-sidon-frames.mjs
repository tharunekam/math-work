import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
export function internalSidonFrames(A,anchors,power=2) {
 if(power!==2&&power!==4)throw Error('Expected quadratic exponent 2 or 4');
 const {plus,minus,neg,rep}=A,N=2187,addF=new Uint8Array(729),mulF=new Uint8Array(729),sq=new Uint8Array(27),fr=new Uint8Array(27);
 for(let x=0;x<27;x++)for(let y=0;y<27;y++){let a=x,b=y,p=0;for(let i=0;i<3;i++){let z=a,w=b,f=1,s=0;while(f<27){s+=(z%3+w%3)%3*f;f*=3;z=Math.floor(z/3);w=Math.floor(w/3);}if(!i)addF[x*27+y]=s;
  const t=b%3;for(let j=0;j<t;j++){let v=0,f=1;for(let k=0;k<3;k++,f*=3)v+=((Math.floor(p/f)%3+Math.floor(a/f)%3)%3)*f;p=v;}
  const top=Math.floor(a/9);a=top+3*((a%3+top)%3)+9*(Math.floor(a/3)%3);b=Math.floor(b/3);
 }mulF[27*x+y]=p;}
 for(let t=0;t<27;t++){sq[t]=mulF[t*27+t];fr[t]=mulF[sq[t]*27+t];}
 if(power===4)for(let t=0;t<27;t++){const v=sq[t];sq[t]=mulF[27*v+v];}
 const fadd=(x,y)=>addF[27*x+y],fneg=x=>fadd(x,x);
 const add6=(u,v)=>fadd(u%27,v%27)+27*fadd(Math.floor(u/27),Math.floor(v/27));
 const neg6=u=>add6(u,u),par=Array.from({length:27},(_,i)=>i+27*sq[i]);
 function spanOf(xs,add,negate){
  const xs0=[0],bs=[],map=new Map([[0,0]]);
  for(const x of xs)if(!map.has(x)){bs.push(x);const n=xs0.length;for(const v of [x,negate(x)])for(let i=0;i<n;i++){const z=add(v,xs0[i]);if(map.has(z))throw Error('Span collision');map.set(z,xs0.length);xs0.push(z);}}
  return {xs0,bs,map};
 }
 const H=spanOf(anchors,plus,x=>neg[x]),report=[];
 for(const h of H.xs0.filter(x=>x&&rep[x]===x).sort((a,b)=>a-b)){
  const project=x=>Math.min(x,plus(x,h),minus(x,h)),Aq=(x,y)=>project(plus(x,y)),nq=x=>project(neg[x]),q=anchors.map(project);
  if(new Set(q).size!==9){report.push({h,status:'colliding-points'});continue;}
  const ds=new Set();for(let i=1;i<9;i++)for(let j=0;j<i;j++){const d=minus(q[i],q[j]);ds.add(Math.min(project(d),project(neg[d])));}
  if(ds.size!==36){report.push({h,status:'repeated-difference',axes:ds.size});continue;}
  const S=spanOf(q,Aq,nq);if(S.bs.length!==5)throw Error('Wrong quotient dimension');
  const rest=q.filter(x=>x&&!S.bs.includes(x)).map(x=>{let p=S.map.get(x);return S.bs.map(()=>{const v=p%3;p=Math.floor(p/3);return v;});});
  const input=[1],used=new Set([0,1]),frames=[];let trials=0,good=0,normal=0;
  function rec(){
   if(input.length<5){for(let t=2;t<27;t++)if(!used.has(t)){input.push(t);used.add(t);rec();used.delete(t);input.pop();}return;}
   trials++;
   for(const c of rest){let u=0,v=0;for(let i=0;i<5;i++)if(c[i]){const t=input[i];u=fadd(u,c[i]===1?t:fneg(t));v=fadd(v,c[i]===1?sq[t]:fneg(sq[t]));}if(sq[u]!==v)return;}
   good++;for(let k=1;k<=2;k++)for(let i=1;i<5;i++){let u=input[i];for(let l=0;l<k;l++)u=fr[u];if(u<input[i])return;if(u>input[i])break;}
   normal++;const T=spanOf(input.map(v=>par[v]),add6,neg6);if(T.bs.length!==5)return;
   let extra=1;while(T.map.has(extra))extra++;
   const ext=par.map(u=>{for(let c=0;c<3;c++){const v=add6(u,c===0?0:c===1?neg6(extra):extra);if(T.map.has(v))return [S.xs0[T.map.get(v)],c];}throw Error('Missing quotient extension');});
   frames.push({parameters:[...input],extra,extension:ext});
  }
  rec();report.push({h,status:'classified',quotient_basis:S.bs,trials,relations:good,frobenius:normal,frames});
 }
 return report;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [out,power='2']=process.argv.slice(2);if(!out)throw Error('Expected OUTPUT');const e=literalSpecimen323();writeFileSync(out,JSON.stringify(internalSidonFrames(e.A,[0,11,243,322,416,892,901,1781,2022],Number(power)))+'\n');}
